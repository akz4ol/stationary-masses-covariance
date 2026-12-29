import Specialize
open Polynomial IntermediateField Module GenericSeven
namespace Geometric
noncomputable section
variable {B : Type} [Field B] [CharZero B]
variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra B R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

theorem lower (f : R →ₐ[B] B) (p : R[X]) (hp : f p.leadingCoeff ≠ 0)
    (L : Type) [Field L] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [FiniteDimensional K L] (hs : (p.map (algebraMap R L)).Splits)
    (a : B[X]) (ha : ∀ (T : Type) [Field T] [Algebra B T],
      ((p.map f.toRingHom).map (algebraMap B T)).Splits → (a.map (algebraMap B T)).Splits) :
    finrank B a.SplittingField ≤ finrank K L := by
  let S := integralClosure R L
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hn : p ≠ 0 := fun h => hp (by simp [h])
  have h₀ := (scaledSplit (show p.map (algebraMap R L) ≠ 0 from fun h => hn (Polynomial.map_injective _ hi (h.trans (Polynomial.map_zero _).symm)))).mpr hs
  rw [integralNormalization_map _ _ ((map_ne_zero_iff _ hi).mpr (leadingCoeff_ne_zero.mpr hn))] at h₀
  have h₁ := descend p.integralNormalization (monic_integralNormalization hn) h₀
  have : (RingHom.ker f.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨algebraMap B R x, by simp⟩)
  have hi' : Function.Injective (algebraMap R S) := fun x y e => hi (by
    rw [IsScalarTower.algebraMap_apply R S L,IsScalarTower.algebraMap_apply R S L y,e])
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S)
    (RingHom.ker f.toRingHom) (by
      intro x hx
      have e : x = 0 := hi' ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      simp [e])
  let _ : Algebra B S := ((algebraMap R S).comp (algebraMap B R)).toAlgebra
  have : IsScalarTower B R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let T := S ⧸ Q
  let _ := Ideal.Quotient.field Q
  let e := Ideal.Quotient.mk Q
  have comm : e.comp (algebraMap R S) = (algebraMap B T).comp f.toRingHom := by
    apply RingHom.ext
    intro x
    change e (algebraMap R S x) = algebraMap B T (f x)
    rw [IsScalarTower.algebraMap_apply B S T,IsScalarTower.algebraMap_apply B R S]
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
    obtain ⟨x,hx⟩ := Field.exists_primitive_element B a.SplittingField
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (j x)
    have hyi : IsIntegral R y := Algebra.IsIntegral.isIntegral y
    have ev : aeval (j x) ((minpoly R y).map f.toRingHom) = 0 := by
      change e y = j x at hy
      rw [← hy,aeval_def,← eval_map,Polynomial.map_map,← comm,← Polynomial.map_map,
        eval_map_apply,eval_map,← aeval_def,minpoly.aeval,map_zero]
    have le := natDegree_le_of_dvd (minpoly.dvd B _ ev) ((minpoly.monic hyi).map _).ne_zero
    rw [minpoly.algHom_eq j j.injective,(minpoly.monic hyi).natDegree_map] at le
    rw [← IntermediateField.finrank_top',← hx,IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral x)]
    apply le.trans
    have b := minpoly.natDegree_le (A := K) (algebraMap S L y)
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hyi,(minpoly.monic hyi).natDegree_map] at b
    exact b
  · rw [leadingCoeff_map_of_leadingCoeff_ne_zero f.toRingHom (p := p) hp]
    exact (map_ne_zero_iff _ (algebraMap B T).injective).mpr hp
end
end Geometric
