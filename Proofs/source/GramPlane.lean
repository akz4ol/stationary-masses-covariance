import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace NormCount
abbrev Pair := ℤ × ℤ
def dot (D : ℤ) (u v : Pair) := u.1*v.1 - D*u.2*v.2
def norm (D : ℤ) (u : Pair) := dot D u u

theorem gram (D : ℤ) (a b x y : Pair) :
    (dot D a b ^ 2 - norm D a * norm D b)*dot D x y =
      dot D a b * (dot D a x * dot D b y + dot D a y * dot D b x) -
      norm D b * dot D a x * dot D a y - norm D a * dot D b x * dot D b y := by
  unfold norm dot
  ring

variable {D M : ℤ} {x y : Pair}

theorem gap (hx : norm D x = M) (hy : norm D y = M) :
    (dot D x y - M)*(x.1+y.1)*(x.2+y.2) =
      (dot D x y + M)*(x.1-y.1)*(x.2-y.2) := by
  unfold norm dot at *
  linear_combination 2*y.1*y.2*hx + 2*x.1*x.2*hy

theorem equal (hx : norm D x = M) (hy : norm D y = M) (hd : D ≠ 0)
    (hm : M ≠ 0) (e : dot D x y = M) : x = y := by
  have z : D*(x.1*y.2-x.2*y.1)^2 = 0 := by
    have w : D*(x.1*y.2-x.2*y.1)^2 = dot D x y ^ 2 - norm D x * norm D y := by
      unfold norm dot
      ring
    rw [w,e,hx,hy]; ring
  have t := sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left hd)
  unfold norm dot at hx
  unfold dot at e
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ hm
    rw [mul_zero]
    linear_combination y.1*hx - x.1*e - D*x.2*t
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hm
  rw [mul_zero]
  linear_combination y.2*hx - x.2*e - x.1*t
end NormCount
