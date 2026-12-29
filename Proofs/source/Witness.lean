import Family
import FullGroup
import Mathlib.RingTheory.MvPolynomial.Basic
open Polynomial Module IntermediateField PhyLean PhyLean.Reversible
open PhyLean.Reversible.InteriorExample
namespace GenericSeven
noncomputable section
set_option maxHeartbeats 2000000

abbrev A := MvPolynomial (Fin 5) ℚ
def universal : A[X] := chart MvPolynomial.X

theorem sizeSpecial : finrank ℚ target.SplittingField = 5040 :=
  (Gal.card_of_separable irr.separable).symm.trans order5040

theorem rationalPoint : ∃ u : Fin 5 → ℚ, (algebraMap ℚ ℝ) ∘ u = inputs chain := by
  have h (i : Fin 5) : inputs chain i ∈ BaseQ := by
    fin_cases i
    · exact chain.rat_mass rational_joint 0
    · exact chain.rat_mass rational_joint 1
    · exact rational_joint 0 1
    · exact rational_joint 0 2
    · exact rational_joint 1 2
  choose u hu using fun i => IntermediateField.mem_bot.mp (h i)
  exact ⟨u,funext hu⟩

theorem witness : ∃ f : A →ₐ[ℚ] ℚ, f universal.leadingCoeff ≠ 0 ∧
    universal.natDegree = 7 ∧
    ∀ (T : Type) [Field T] [Algebra ℚ T],
      ((universal.map f.toRingHom).map (algebraMap ℚ T)).Splits →
      (target.map (algebraMap ℚ T)).Splits := by
  obtain ⟨u,hu⟩ := rationalPoint
  obtain ⟨p,ip,dp,ev,s,hs,fields⟩ := sharp_chart
  obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp (chain.rat_mass rational_joint 2)
  have nr : r ≠ 0 := by
    intro e
    exact (chain.positive 2).ne' (hr.symm.trans (by rw [e,map_zero]))
  let f : A →ₐ[ℚ] ℚ := MvPolynomial.aeval u
  have key : universal.map f.toRingHom = C (r^7) * p := by
    have h : f.toRingHom ∘ MvPolynomial.X = u := by
      funext i
      exact MvPolynomial.aeval_X u i
    rw [universal,maps,h]
    apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    rw [maps,hu]
    apply Polynomial.funext
    intro t
    rw [identity,eval_map,← aeval_def,map_mul,aeval_C,map_pow,hr,ev]
  have dg : (universal.map f.toRingHom).natDegree = 7 := by
    rw [key,natDegree_C_mul (pow_ne_zero 7 nr),dp]
  have du : universal.natDegree = 7 :=
    le_antisymm (degreeBound _) (dg ▸ natDegree_map_le (f := f.toRingHom) (p := universal))
  refine ⟨f,?_,du,?_⟩
  · intro e
    have lt := natDegree_map_lt' (f := f.toRingHom) (p := universal) e (by omega)
    omega
  · intro T _ _ sp
    rw [key,Polynomial.map_mul] at sp
    have ps : (p.map (algebraMap ℚ T)).Splits :=
      sp.of_dvd (mul_ne_zero (Polynomial.map_ne_zero (C_ne_zero.mpr (pow_ne_zero 7 nr)))
        (Polynomial.map_ne_zero ip.ne_zero)) (dvd_mul_left _ _)
    have m : chain.negativePart ∈ ℚ⟮s⟯ := fields ▸ mem_adjoin_simple_self _ _
    apply IntermediateField.splits_of_mem_adjoin ℚ ℝ _ m
    intro x hx
    obtain rfl : x = s := hx
    exact ⟨(show IsAlgebraic ℚ x from ⟨p,ip.ne_zero,hs⟩).isIntegral,
      ps.of_dvd (Polynomial.map_ne_zero ip.ne_zero) (Polynomial.map_dvd _ (minpoly.dvd ℚ _ hs))⟩
end
end GenericSeven
