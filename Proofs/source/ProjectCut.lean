import ProjectPowers
open Polynomial Sectional Finset
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2200000
variable {K : Type} [Field K] {a b c : K[X]}
def cut (a b c : K[X]) (w : BasisIdx → K) :=
  ∑ i, C (w i)*term a b c i
theorem sizeCut (h : Chart a b c) (w : BasisIdx → K) :
    (cut a b c w).natDegree ≤ 350 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  unfold term
  apply natDegree_mul_le.trans
  apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
  simp only [natDegree_pow]
  have u := h.ha
  have v := h.hb
  have z := h.top.le
  calc
    _ ≤ i.1.val*7+i.2.val*7+(50-i.1.val-i.2.val)*7 := by gcongr
    _ = _ := by omega

theorem termQuot (x y z : K) (nz : z ≠ 0) (i : BasisIdx) :
    (x/z)^i.1.val*(y/z)^i.2.val*z^50 = term x y z i := by
  have e := congrArg (fun k : ℕ => z^k) (sizeEq i)
  rw [← e,pow_add,pow_add,div_pow,div_pow,div_mul_div_comm,← mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ nz))]
  rfl

theorem nonzeroCut (h : Chart a b c) {w : BasisIdx → K} (n : w ≠ 0) :
    cut a b c w ≠ 0 := by
  intro z
  apply n
  apply jointPowers h.trans h.rank h.outside
  apply mul_right_cancel₀ (pow_ne_zero 50 (neP h.nc))
  rw [zero_mul,sum_mul]
  have e := congrArg liftP z
  rw [cut,map_sum,map_zero] at e
  refine Eq.trans (sum_congr rfl ?_) e
  intro i _
  rw [map_mul,RatFunc.algebraMap_C,term,map_mul,map_mul,map_pow,map_pow,map_pow,
    mul_assoc (algebraMap _ _ _),mul_assoc (algebraMap _ _ _),ratio,ratio,
    termQuot _ _ _ (neP h.nc)]
  rfl
#print axioms nonzeroCut
end
end TraceSeven.Projective
