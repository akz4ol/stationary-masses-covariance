import Prime11
import Prime13
import Lift
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
open Polynomial NumberField Module
open scoped NumberField
namespace HilbertLocal
noncomputable section
set_option maxHeartbeats 3000000

variable (b : ℤ[X]) (hm : b.Monic)
local notation "p" => b.map (algebraMap ℤ ℚ)
local notation "L" => Polynomial.SplittingField (b.map (algebraMap ℤ ℚ))
local instance sp : Fact ((p).map (algebraMap ℚ L)).Splits :=
  ⟨SplittingField.splits _⟩
include hm in
theorem order (d : b.natDegree = 7)
    (a : b.map (Int.castRingHom (ZMod 11)) = HilbertEleven.reduced)
    (r : ∀ (K : Type) [Field K] [CharP K 13] (f : ℤ →+* K), b.map f = pattern K) :
    5040 ≤ finrank ℚ L := by
  classical
  have h : Irreducible b := Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 11)) b hm (by rw [a]; exact HilbertEleven.irreducible11)
  have irr : Irreducible p :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp h
  have hd : (p).natDegree = 7 := (hm.natDegree_map _).trans d
  have seven : Fintype.card ((p).rootSet L) = 7 :=
    (card_rootSet_eq_natDegree irr.separable (SplittingField.splits _)).trans hd
  have : IsSplittingField ℚ L (p) := Polynomial.IsSplittingField.splittingField _
  have : NumberField L := NumberField.of_module_finite ℚ L
  have : Normal ℚ L := Normal.of_isSplittingField p
  have : IsGalois ℚ L := { }
  let x : (p).rootSet L → 𝓞 L := fun i => ⟨i.val,b,hm,by
    erw [← eval_map,IsScalarTower.algebraMap_eq ℤ ℚ L,← Polynomial.map_map,eval_map]
    exact (mem_rootSet.mp i.property).2⟩
  have prod : b.map (algebraMap ℤ (𝓞 L)) = ∏ i, (X - C (x i)) := by
    apply Polynomial.map_injective (algebraMap (𝓞 L) L) (IsFractionRing.injective _ _)
    rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq,Polynomial.map_prod]
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (hm.map _) ?_ ?_
    · apply Fintype.prod_dvd_of_coprime
      · intro i j hij
        exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _
          (sub_ne_zero.mpr (fun e => hij (Subtype.ext e))))
      · intro i
        rw [dvd_iff_isRoot,IsRoot.def,IsScalarTower.algebraMap_eq ℤ ℚ L,
          ← Polynomial.map_map,eval_map]
        exact (mem_rootSet.mp i.property).2
    · rw [hm.natDegree_map,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,seven,d]
  obtain ⟨Q,hQ,σ,hchar,hf⟩ := SepticLift.lift L 13
  let _ := Ideal.Quotient.field Q
  let y : (p).rootSet L → 𝓞 L ⧸ Q := fun i => Ideal.Quotient.mk Q (x i)
  have sw : (Gal.galActionHom (p) L (Gal.restrict (p) L σ)).IsSwap := by
    apply swap_of_pattern seven y
    · have e := congrArg (Polynomial.map (Ideal.Quotient.mk Q)) prod
      rw [Polynomial.map_map,r _ ((Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 L))),Polynomial.map_prod] at e
      simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at e
      exact e.symm
    · intro i
      unfold y
      rw [← hf]
      apply congrArg
      apply Subtype.ext
      exact Gal.galActionHom_restrict (p) L σ i
  have inj := Gal.galActionHom_injective (p) L
  have bj : Function.Bijective (Gal.galActionHom (p) L) := by
    refine ⟨inj,MonoidHom.range_eq_top.mp ?_⟩
    refine Equiv.Perm.subgroup_eq_top_of_swap_mem ?_ ?_ ⟨_,rfl⟩ sw
    · rw [seven]; decide
    · rw [seven,Fintype.card_eq_nat_card,Nat.card_congr (MonoidHom.ofInjective inj).toEquiv.symm]
      simpa only [hd] using Gal.prime_degree_dvd_card irr (by rw [hd]; decide)
  rw [← IsGalois.card_aut_eq_finrank]
  change 5040 ≤ Nat.card (p).Gal
  rw [Nat.card_congr (Equiv.ofBijective _ bj),
    Nat.card_eq_fintype_card,Fintype.card_perm,seven]
  decide
end
end HilbertLocal
