import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
open Finset
namespace HeightDet

theorem linearLoss (m : ℕ) : (∑ i : Fin m, (m - i.val)) * 2 = m * (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [add_mul,ih]
    ring

theorem surfaceLoss (m : ℕ) :
    (∑ i : Fin m × Fin m, (m - (i.1.val + i.2.val))) * 6 = m * (m+1) * (m+2) := by
  simp only [Fintype.sum_prod_type]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,zero_add,Fin.val_succ,Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    have h (i : Fin m) : (∑ j : Fin (m+1), (m - (i.val + j.val))) =
        ∑ j : Fin m, (m - (i.val + j.val)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_eq_zero_of_le (Nat.le_add_left m i.val),add_zero]
    simp_rw [h]
    rw [add_mul,ih,show (6:ℕ) = 2*3 by decide,← mul_assoc,linearLoss]
    simp only [Nat.succ_eq_add_one]
    ring
end HeightDet
