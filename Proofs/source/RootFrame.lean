import SymRes
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.RingTheory.Polynomial.IntegralNormalization
open Polynomial
namespace HeightCount
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable (p : ℚ[X])

structure Frame (p : ℚ[X]) where
  z : Seven → p.SplittingField
  perm : Gal(p.SplittingField/ℚ) →* G
  moves : ∀ σ i, σ (z i) = z (perm σ i)
  product : p.map (algebraMap ℚ p.SplittingField) = ∏ i, (X + C (z i))
  onto : Function.Surjective (MvPolynomial.aeval z : Labels →ₐ[ℚ] p.SplittingField)
  faithful : Function.Injective perm

local instance sp : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) :=
  ⟨SplittingField.splits _⟩

theorem frame (m : p.Monic) (d : p.natDegree = 7) (s : p.Separable) : Nonempty (Frame p) := by
  let E := p.SplittingField
  have : IsSplittingField ℚ E p := Polynomial.IsSplittingField.splittingField _
  have seven : Fintype.card (p.rootSet E) = 7 :=
    (card_rootSet_eq_natDegree s (SplittingField.splits p)).trans d
  let e := Fintype.equivFinOfCardEq seven
  let z : Seven → E := fun i => -(e.symm i).val
  let ρ : Gal(E/ℚ) →* G := (Equiv.permCongrHom e).toMonoidHom.comp
    ((Gal.galActionHom p E).comp (Gal.restrict p E))
  have mv (σ : Gal(E/ℚ)) (i : Seven) : σ (z i) = z (ρ σ i) := by
    change σ (-(e.symm i).val) =
      -(e.symm (e (Gal.galActionHom p E (Gal.restrict p E σ) (e.symm i)))).val
    rw [map_neg,e.symm_apply_apply,Gal.galActionHom_restrict]
  have onto : Function.Surjective (MvPolynomial.aeval z : Labels →ₐ[ℚ] E) := by
    let f : Labels →ₐ[ℚ] E := MvPolynomial.aeval z
    have h : Algebra.adjoin ℚ (p.rootSet E : Set E) ≤ f.range := by
      apply Algebra.adjoin_le
      intro a ha
      refine ⟨-MvPolynomial.X (e ⟨a,ha⟩),?_⟩
      simp [f,z]
      exact neg_neg a
    rw [IsSplittingField.adjoin_rootSet] at h
    exact fun a => h (show a ∈ (⊤ : Subalgebra ℚ E) from trivial)
  refine ⟨⟨z,ρ,mv,?_,onto,?_⟩⟩
  · simp only [z,map_neg,← sub_eq_add_neg]
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (m.map _) ?_ ?_
    · apply Fintype.prod_dvd_of_coprime
      · intro i j hij
        exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _
          (sub_ne_zero.mpr (fun eq => hij (e.symm.injective (Subtype.ext eq)))))
      · intro i
        rw [dvd_iff_isRoot,IsRoot.def,eval_map]
        exact (mem_rootSet.mp (e.symm i).property).2
    · rw [m.natDegree_map,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin,d]
  · intro σ τ h
    have eq : σ.toAlgHom.comp (MvPolynomial.aeval z : Labels →ₐ[ℚ] E) =
        τ.toAlgHom.comp (MvPolynomial.aeval z : Labels →ₐ[ℚ] E) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,AlgEquiv.coe_toAlgHom,mv,h]
    ext x
    obtain ⟨u,rfl⟩ := onto x
    exact DFunLike.congr_fun eq u
end
end HeightCount
