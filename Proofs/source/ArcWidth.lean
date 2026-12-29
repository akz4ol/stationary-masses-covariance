import ParaMap
namespace NormCount
set_option maxHeartbeats 1800000

theorem width {a b c i j n : ℤ} (nz : a ≠ 0)
    (same : decide (0 ≤ 2*a*i+b) = decide (0 ≤ 2*a*j+b))
    (x : |c+a*i^2+b*i| ≤ n) (y : |c+a*j^2+b*j| ≤ n) :
    (i-j)^2 ≤ 2*n := by
  have l : |a*(i-j)| ≤ |a*(i+j)+b| := by
    rw [decide_eq_decide] at same
    rw [mul_sub,mul_add,abs_eq_max_neg,abs_eq_max_neg]
    rcases le_or_gt 0 (2*a*i+b) with h|h
    · have t := same.mp h
      simp only [max_le_iff]
      constructor <;> apply le_max_of_le_left <;> linarith
    have t := mt same.mpr (not_le.mpr h)
    simp only [max_le_iff]
    constructor <;> apply le_max_of_le_right <;> linarith
  calc
    _ ≤ |a| * (i-j)^2 := le_mul_of_one_le_left (sq_nonneg _) (by have := abs_pos.mpr nz; omega)
    _ = |a*(i-j)| * |i-j| := by rw [abs_mul,mul_assoc,← sq,sq_abs]
    _ ≤ |a*(i+j)+b| * |i-j| := mul_le_mul_of_nonneg_right l (abs_nonneg _)
    _ = |(c+a*i^2+b*i)-(c+a*j^2+b*j)| := by rw [← abs_mul]; congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans ((add_le_add x y).trans (by omega))

namespace Arc
def side (w : Arc) (i : ℤ) : Bool :=
  if w.a = 0 then decide (0 ≤ 2*w.c*i+w.d) else decide (0 ≤ 2*w.a*i+w.b)
def move (w : Arc) (j : ℤ) : Arc :=
  ⟨(w.atZ j).1,(w.atZ j).2,w.a,2*w.a*j+w.b,w.c,2*w.c*j+w.d⟩

theorem moveReg {w : Arc} (h : w.regular) (j : ℤ) : (w.move j).regular := by
  simp only [move,regular]
  rw [show w.a * (2*w.c*j+w.d) - (2*w.a*j+w.b)*w.c = w.a*w.d-w.b*w.c by ring]
  exact h

theorem atMove (w : Arc) (j i : ℤ) : (w.move j).atZ (i-j) = w.atZ i := by
  ext <;> simp only [move,atZ] <;> ring

def inside (w : Arc) (n : ℕ) (i : ℤ) :=
  |(w.atZ i).1| ≤ (n:ℤ)^11 ∧ |(w.atZ i).2| ≤ (n:ℤ)^11

theorem short {w : Arc} (h : w.regular) {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : w.inside n i) (hj : w.inside n j) (e : w.side i = w.side j) :
    |i-j| ≤ 2*(n:ℤ)^6 := by
  have z : (i-j)^2 ≤ 2*(n:ℤ)^11 := by
    by_cases a : w.a = 0
    · have c : w.c ≠ 0 := fun r => h (by rw [a,r];ring)
      exact width c (by simpa only [side,if_pos a] using e) hi.2 hj.2
    exact width a (by simpa only [side,if_neg a] using e) hi.1 hj.1
  have l : (n:ℤ)^11 ≤ (n:ℤ)^12 := pow_le_pow_right₀ (by omega) (by decide)
  rw [abs_le]
  constructor <;> nlinarith [show 0 ≤ (n:ℤ)^6 by positivity,show 0 ≤ (n:ℤ)^12 by positivity]
end Arc
end NormCount
