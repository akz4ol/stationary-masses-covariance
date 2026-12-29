import Vertical
open Polynomial GenericSeven
namespace FixedMass
variable {K : Type} [Field K] {a b c : K}
set_option maxHeartbeats 1500000

private theorem linAux (a b c x y z r s l i k : K) (h : a+b+c=1) :
    let f := fun L M N : K =>
      let e := (a-L-M)*s-L*r
      let j := L*s-(b-L-N)*r
      let g := M*s-N*r
      a*(b*y^2*g-c*z^2*j)+b*(c*z^2*e-a*x^2*g)+c*(a*x^2*j-b*y^2*e)
    let g := fun A B D => f (a*b+A) (a*c+B) (b*c+D)
    g l i k = l*g 1 0 0 + i*g 0 1 0 + k*g 0 0 1 := by
  have eq : c = 1-a-b := by linear_combination h
  rw [eq]
  dsimp
  ring

theorem linearNet [CharZero K] (u : Mass a b c) (l i k : K) :
    P a b c l i k = C l * P a b c 1 0 0 + C i * P a b c 0 1 0 + C k * P a b c 0 0 1 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply Polynomial.funext
  intro s
  simp only [eval_add,eval_mul,eval_C,affine u]
  unfold net
  exact linAux a b c c (c*s) (-(a+b*s)) _ _ l i k u.total

theorem massOfPositive {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+b+c=1) (x : 2*a ≠ 1) (y : 2*b ≠ 1) (z : 2*c ≠ 1) :
    Mass (a : ℂ) (b : ℂ) (c : ℂ) := by
  have ab := (add_pos ha hb).ne'
  have bc := (add_pos hb hc).ne'
  have ca := (add_pos hc ha).ne'
  constructor <;> norm_cast <;> first | assumption | positivity
end FixedMass
