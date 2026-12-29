import AuxPoly
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Localization.FractionRing
open Polynomial
namespace HeightDet
noncomputable section

abbrev keyMap := algebraMap Q2 (FractionRing Q2)
def cut (P : Q2[X]) {D : ℕ} (c : Rows D → ℚ) := resultant P (relation c)

theorem nontrivialCut {P : Q2[X]} (irr : Irreducible (P.map keyMap))
    (deg : 7 ≤ P.natDegree) {D : ℕ} {c : Rows D → ℚ} (hc : c ≠ 0) : cut P c ≠ 0 := by
  have inj : Function.Injective keyMap := IsFractionRing.injective _ _
  have m (q : Q2[X]) : (q.map keyMap).natDegree = q.natDegree :=
    by
      by_cases z : q = 0
      · simp [z]
      exact natDegree_map_of_leadingCoeff_ne_zero keyMap
        ((map_ne_zero_iff _ inj).mpr (leadingCoeff_ne_zero.mpr z))
  intro e
  have r := congrArg keyMap e
  rw [cut,← resultant_map_map,map_zero,← m P,← m (relation c)] at r
  have d := irr.dvd_iff_not_isCoprime.mpr (resultant_eq_zero_iff.mp r).2
  have h := natDegree_le_of_dvd d ((Polynomial.map_ne_zero_iff inj).mpr (relNe hc))
  rw [m,m] at h
  have := relDeg c
  omega

theorem cutEval {P : Q2[X]} (deg : 7 ≤ P.natDegree)
    {D : ℕ} {c : Rows D → ℚ} {x y z : ℤ}
    (h : (P.map (ratPair x y)).eval (z:ℚ) = 0)
    (e : ∑ i, c i * (feature x y z i : ℚ) = 0) :
    ratPair x y (cut P c) = 0 := by
  obtain ⟨u,v,_,_,a⟩ := exists_mul_add_mul_eq_C_resultant P (relation c) le_rfl le_rfl
    (.inl (by omega))
  have t := congrArg (fun q : Q2[X] => (q.map (ratPair x y)).eval (z:ℚ)) a
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_add,eval_mul,
    eval_C,h,relEval,e,zero_mul,add_zero] at t
  exact t.symm
end
end HeightDet
