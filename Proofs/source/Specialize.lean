import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.MvPolynomial.Basic
open Polynomial IntermediateField Module
namespace GenericSeven
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℚ R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

theorem scaledSplit {F : Type} [Field F] {p : F[X]} (hp : p ≠ 0) :
    p.integralNormalization.Splits ↔ p.Splits := by
  have h := leadingCoeff_ne_zero.mpr hp
  have e : p.integralNormalization * C p.leadingCoeff = p.scaleRoots p.leadingCoeff :=
    integralNormalization_mul_C_leadingCoeff p
  constructor
  · intro t
    have u := (t.mul (Splits.C p.leadingCoeff))
    rw [e] at u
    have v := u.scaleRoots p.leadingCoeff⁻¹
    rwa [← scaleRoots_mul,mul_inv_cancel₀ h,scaleRoots_one] at v
  · intro t
    have u := t.scaleRoots p.leadingCoeff
    rw [← e] at u
    exact u.of_dvd (mul_ne_zero (monic_integralNormalization hp).ne_zero (C_ne_zero.mpr h))
      (dvd_mul_right _ _)

omit [IsDomain R] [IsIntegrallyClosed R] [Algebra ℚ R] in
theorem descend {L : Type} [Field L] [Algebra R L] (p : R[X]) (hm : p.Monic)
    (hs : (p.map (algebraMap R L)).Splits) :
    (p.map (algebraMap R (integralClosure R L))).Splits := by
  apply Splits.of_splits_map_of_injective (i := algebraMap (integralClosure R L) L)
    (fun _ _ h => Subtype.ext h)
  · rwa [Polynomial.map_map,← IsScalarTower.algebraMap_eq]
  · rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq]
    intro a ha
    refine ⟨⟨a,p,hm,?_⟩,rfl⟩
    rw [← eval_map]
    exact (mem_roots (hm.map _).ne_zero).mp ha

theorem lower (f : R →ₐ[ℚ] ℚ) (p : R[X]) (hp : f p.leadingCoeff ≠ 0)
    (L : Type) [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [FiniteDimensional K L] (hs : (p.map (algebraMap R L)).Splits)
    (a : ℚ[X]) (ha : ∀ (T : Type) [Field T] [Algebra ℚ T],
      ((p.map f.toRingHom).map (algebraMap ℚ T)).Splits → (a.map (algebraMap ℚ T)).Splits) :
    finrank ℚ a.SplittingField ≤ finrank K L := by
  let S := integralClosure R L
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hn : p ≠ 0 := fun h => hp (by simp [h])
  have h₀ := (scaledSplit (show p.map (algebraMap R L) ≠ 0 from fun h => hn (Polynomial.map_injective _ hi (h.trans (Polynomial.map_zero _).symm)))).mpr hs
  rw [integralNormalization_map _ _ ((map_ne_zero_iff _ hi).mpr (leadingCoeff_ne_zero.mpr hn))] at h₀
  have h₁ := descend p.integralNormalization (monic_integralNormalization hn) h₀
  have : (RingHom.ker f.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨algebraMap ℚ R x, f.commutes x⟩)
  have hi' : Function.Injective (algebraMap R S) := fun x y e => hi (by
    rw [IsScalarTower.algebraMap_apply R S L,IsScalarTower.algebraMap_apply R S L y,e])
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S)
    (RingHom.ker f.toRingHom) (by
      intro x hx
      have e : x = 0 := hi' ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      simp [e])
  let _ : Algebra ℚ S := ((algebraMap R S).comp (algebraMap ℚ R)).toAlgebra
  have : IsScalarTower ℚ R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let T := S ⧸ Q
  let _ := Ideal.Quotient.field Q
  let e := Ideal.Quotient.mk Q
  have comm : e.comp (algebraMap R S) = (algebraMap ℚ T).comp f.toRingHom := by
    apply RingHom.ext
    intro x
    change e (algebraMap R S x) = algebraMap ℚ T (f x)
    rw [IsScalarTower.algebraMap_apply ℚ S T,IsScalarTower.algebraMap_apply ℚ R S]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub,← Ideal.mem_comap,hq,RingHom.mem_ker]
    simp
  change (p.integralNormalization.map (algebraMap R S)).Splits at h₁
  have t := h₁.map e
  rw [Polynomial.map_map,comm,← Polynomial.map_map,← integralNormalization_map f.toRingHom p hp,
    ← integralNormalization_map _ _] at t
  · have hpn : p.map f.toRingHom ≠ 0 := by
      apply ne_of_apply_ne leadingCoeff
      rw [leadingCoeff_map_of_leadingCoeff_ne_zero f.toRingHom (p := p) hp,leadingCoeff_zero]
      exact hp
    have sp := (scaledSplit (Polynomial.map_ne_zero hpn)).mp t
    let j := SplittingField.lift a (ha T sp)
    obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ a.SplittingField
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (j x)
    have hyi : IsIntegral R y := Algebra.IsIntegral.isIntegral y
    have ev : aeval (j x) ((minpoly R y).map f.toRingHom) = 0 := by
      change e y = j x at hy
      rw [← hy,aeval_def,← eval_map,Polynomial.map_map,← comm,← Polynomial.map_map,
        eval_map_apply,eval_map,← aeval_def,minpoly.aeval,map_zero]
    have le := natDegree_le_of_dvd (minpoly.dvd ℚ _ ev) ((minpoly.monic hyi).map _).ne_zero
    rw [minpoly.algHom_eq j j.injective,(minpoly.monic hyi).natDegree_map] at le
    rw [← IntermediateField.finrank_top',← hx,IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral x)]
    apply le.trans
    have b := minpoly.natDegree_le (A := K) (algebraMap S L y)
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hyi,(minpoly.monic hyi).natDegree_map] at b
    exact b
  · rw [leadingCoeff_map_of_leadingCoeff_ne_zero f.toRingHom (p := p) hp]
    exact (map_ne_zero_iff _ (algebraMap ℚ T).injective).mpr hp
end
end GenericSeven
