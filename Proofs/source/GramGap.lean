import GramPlane
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
namespace NormCount
variable {D M : ℤ} {x y : Pair}

def cell (a : ℤ) := (decide (a = 0),decide (0 ≤ a),Nat.log 2 a.natAbs)

theorem ratio {a b : ℕ} (ha : a ≠ 0) (e : Nat.log 2 a = Nat.log 2 b) : b < 2*a := by
  have j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  rw [← e,pow_succ] at j
  have t := Nat.pow_log_le_self 2 ha
  omega

theorem near {a b : ℤ} (e : cell a = cell b) :
    (a = 0 ∧ b = 0) ∨ (a+b ≠ 0 ∧ 3*|a-b| ≤ |a+b|) := by
  simp only [cell,Prod.mk.injEq,decide_eq_decide] at e
  by_cases z : a = 0
  · exact .inl ⟨z,e.1.mp z⟩
  have t := ratio (Int.natAbs_ne_zero.mpr z) e.2.2
  have u := ratio (Int.natAbs_ne_zero.mpr (mt e.1.mpr z)) e.2.2.symm
  right
  rw [abs_eq_max_neg,abs_eq_max_neg]
  omega

theorem tagGap (hx : norm D x = M) (hy : norm D y = M)
    (hd : D ≠ 0) (hm : M ≠ 0) (dv : M ∣ 2*dot D x y)
    (a : cell x.1 = cell y.1) (b : cell x.2 = cell y.2) : x = y := by
  have u := near a
  have v := near b
  have z (i j : ℤ) (h : i*i = j*j) (q : (i = 0 ∧ j = 0) ∨ (i+j ≠ 0 ∧ 3*|i-j| ≤ |i+j|)) :
      i = j := by
    rcases q with q|q
    · exact q.1.trans q.2.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (i-j)*(i+j) = 0 by nlinarith)).resolve_right q.1)
  rcases u with ⟨l,r⟩|⟨nx,u⟩
  · have e := hx.trans hy.symm
    simp only [norm,dot,l,r,zero_mul,zero_sub,neg_inj,mul_assoc] at e
    exact Prod.ext (l.trans r.symm) (z _ _ (mul_left_cancel₀ hd e) v)
  rcases v with ⟨l,r⟩|⟨ny,v⟩
  · have e := hx.trans hy.symm
    simp only [norm,dot,l,r,mul_zero,sub_zero] at e
    exact Prod.ext (z _ _ e (.inr ⟨nx,u⟩)) (l.trans r.symm)
  have h := congrArg (fun i : ℤ => |i|) (gap hx hy)
  simp only [abs_mul] at h
  have k : 9 * |dot D x y - M| ≤ |dot D x y + M| := by
    apply le_of_mul_le_mul_right _ (mul_pos (abs_pos.mpr nx) (abs_pos.mpr ny))
    calc
      _ = |dot D x y + M| * ((3*|x.1-y.1|)*(3*|x.2-y.2|)) := by
        linear_combination 9*h
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul u v (by positivity) (abs_nonneg _)) (abs_nonneg _)
  apply equal hx hy hd hm
  by_contra ne
  have d : M ∣ 2*(dot D x y - M) := by
    rw [mul_sub]
    exact dvd_sub dv (dvd_mul_left _ _)
  have w := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide : (2:ℤ) ≠ 0)
    (sub_ne_zero.mpr ne))) (show |M| ∣ |2*(dot D x y-M)| by rwa [abs_dvd,dvd_abs])
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at w
  rw [abs_eq_max_neg,abs_eq_max_neg] at k
  rw [abs_eq_max_neg,abs_eq_max_neg] at w
  omega
end NormCount
