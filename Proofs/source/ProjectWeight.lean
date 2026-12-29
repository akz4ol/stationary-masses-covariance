import ProjectDerivative
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 1800000
theorem weightBound {n E : ℕ} (hn : 315 ≤ n) {w : FitIdx → ℤ}
    (hw : ∀ i, |w i| ≤ (n:ℤ)^E) {a b c : ℤ}
    (ha : |a| ≤ (n:ℤ)^3) (hb : |b| ≤ (n:ℤ)^3) (hc : |c| ≤ (n:ℤ)^3) :
    (c*evalTest (slope w) a b c).natAbs ≤ n^((E+154)+1) := by
  have s (i : BasisIdx) : |slope w i| ≤ (n:ℤ)^E*n := by
    rw [slope,abs_mul,abs_of_nonneg (show 0 ≤ (i.2.val:ℤ)+1 by positivity)]
    exact mul_le_mul (hw _) (by omega) (by positivity) (by positivity)
  have t : |evalTest (slope w) a b c| ≤ (n:ℤ)*(((n:ℤ)^3)^50*((n:ℤ)^E*n)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ _ (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (termBound ha hb hc i) (s i) (abs_nonneg _) (by positivity))).trans
    rw [nsmul_eq_mul,card_univ,show Fintype.card BasisIdx = 315 by simp [BasisIdx]]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have u : |c*evalTest (slope w) a b c| ≤ (n:ℤ)^((E+154)+1) := by
    rw [abs_mul]
    apply (mul_le_mul hc t (abs_nonneg _) (by positivity)).trans
    rw [pow_add,pow_add,pow_one]
    exact le_of_eq (by ring)
  rw [← Int.natCast_natAbs] at u
  exact_mod_cast u
#print axioms weightBound
end
end TraceSeven.Projective
