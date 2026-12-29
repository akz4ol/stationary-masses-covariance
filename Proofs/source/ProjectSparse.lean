import ProjectDerivative
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 1800000
variable {I : Type} {S : Finset I} {a b c : I → ℤ} {M : ℕ}
theorem Sparse.testBound (ok : Sparse a b c S M) (w : BasisIdx → ℤ) (h : w ≠ 0) :
    (S.filter fun i => evalTest w (a i) (b i) (c i) = 0).card ≤ M := by
  have nw : (fun j => (w j : ℚ)) ≠ 0 := by
    intro e
    apply h
    funext j
    have t : (w j : ℚ) = 0 := congrFun e j
    exact_mod_cast t
  apply le_trans _ (ok _ nw)
  apply card_le_card
  intro i hi
  obtain ⟨l,e⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨l,?_⟩
  have t := congrArg (Int.castRingHom ℚ) e
  rw [evalTest,map_sum,map_zero] at t
  simpa only [map_mul,Int.coe_castRingHom,mul_comm] using t

theorem Sparse.denomBound (ok : Sparse a b c S M) :
    (S.filter fun i => c i = 0).card ≤ M := by
  let j : BasisIdx := (0,0)
  let w : BasisIdx → ℤ := fun i => if i = j then 1 else 0
  have e : w ≠ 0 := by intro t; have u := congrFun t j; simp [w] at u
  apply le_trans _ (ok.testBound w e)
  apply card_le_card
  intro i hi
  obtain ⟨l,u⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨l,by simp [evalTest,w,j,term,u]⟩

theorem flatNe {w : FitIdx → ℤ} (nw : w ≠ 0) (h : slope w = 0) : flat w ≠ 0 := by
  intro e
  apply nw
  funext i
  rcases i with ⟨i,j⟩
  cases j using Fin.cases with
  | zero => simpa [flat] using congrFun e (i,0)
  | succ j =>
    have t := congrFun h (i,j)
    exact (mul_eq_zero.mp (show w (i,j.succ)*((j.val:ℤ)+1)=0 from t)).resolve_right (by omega)
#print axioms Sparse.denomBound
end
end TraceSeven.Projective
