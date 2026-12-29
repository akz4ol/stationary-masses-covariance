import RectFit
import CriticalCost
open Polynomial Finset
namespace HeightDet
noncomputable section
set_option maxHeartbeats 1800000
variable {a b d n : ℕ}
def slopeCost (d : ℕ) := 1 + (coeffCost d + 11*d + 1 + 11*d)

theorem boxSlope {w : Rect a b → ℤ} (ha : a ≤ d) (hb : b ≤ d)
    (hn : slots d ≤ n) (c : ∀ i, |w i| ≤ (n:ℤ)^coeffCost d)
    {x y : ℤ} (hx : |x| ≤ (n:ℤ)^11) (hy : |y| ≤ (n:ℤ)^11) :
    (dy (boxPoly w) (x,y)).natAbs ≤ n^slopeCost d := by
  have dn : d+1 ≤ n := (Nat.le_mul_of_pos_right (d+1) (Nat.succ_pos d)).trans hn
  have pos : 1 ≤ (n:ℤ) := by omega
  let v (i : Rect a b) := w i * x^i.2.val * (i.1.val:ℤ) * y^(i.1.val-1)
  have e : dy (boxPoly w) (x,y) = ∑ i, v i := by
    simp only [dy,line,boxPoly,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_C,
      derivative_sum,derivative_C_mul_X_pow,eval_finsetSum,v]
  let L := (n:ℤ)^coeffCost d * ((n:ℤ)^11)^d * n * ((n:ℤ)^11)^d
  have t (i : Rect a b) : |v i| ≤ L := by
    have q : i.1.val ≤ d := (Nat.le_of_lt_succ i.1.isLt).trans hb
    have r : i.2.val ≤ d := (Nat.le_of_lt_succ i.2.isLt).trans ha
    unfold v L
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul (c i) (powerBound hx pos r)
      (abs_nonneg _) (by positivity)) (by omega) (by positivity) (by positivity))
      (powerBound hy pos (by omega)) (abs_nonneg _) (by positivity)
  have bound : |dy (boxPoly w) (x,y)| ≤ (n:ℤ)^slopeCost d := by
    rw [e]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := univ) (fun i _ => t i)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (show (Fintype.card (Rect a b):ℤ) ≤ n by
      exact_mod_cast (slotBound ha hb).trans hn) (show 0 ≤ L by unfold L; positivity)).trans
    unfold L slopeCost
    simp only [pow_add,pow_mul,pow_one,le_refl]
  rw [← Int.natCast_natAbs] at bound
  exact_mod_cast bound
end
end HeightDet
