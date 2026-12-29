import Half
open Polynomial GenericSeven
namespace HalfMass
noncomputable section
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [CharZero K] {a b t : K}
def D (a b : K) : K[X] := 1-C a-C b
def V (a b : K) := C a*D a b^2+(C b*(D a b*X)^2+D a b*(-(C a+C b*X))^2)
def J (a b : K) := C a*D a b^3+(C b*(D a b*X)^3+D a b*(-(C a+C b*X))^3)
def T (a b : K) :=
  D a b*(D a b*X)+D a b*(-(C a+C b*X))+(D a b*X)*(-(C a+C b*X))

omit [CharZero K] in
theorem firstOrder {p : K[X]} (h : p.eval t = 0) :
    ∃ q, p = (X-C t)*q ∧ q.eval t = p.derivative.eval t := by
  obtain ⟨q,e⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot t from h))
  exact ⟨q,e,by rw [e,derivative_mul]; simp⟩

theorem atHalf (h : branch a b t) :
    (J a b).eval t = 0 ∧ (J a b).derivative.eval t = 0 ∧
    (V a b).eval t = (1-a-b)^2 ∧ (V a b-(D a b*X)^2).eval t = 0 := by
  simp only [V,J,D,derivative_add,derivative_mul,derivative_neg,derivative_sub,
    derivative_C,derivative_X,derivative_one,derivative_pow,eval_add,eval_sub,eval_mul,
    eval_neg,eval_pow,eval_X,eval_C,eval_one,eval_zero]
  rcases h with ⟨u,rfl⟩|⟨u|u,rfl⟩
  · rw [show b = 1/2-a by linear_combination u]
    norm_num; repeat' first | constructor | ring
  all_goals rw [u]; norm_num; repeat' first | constructor | ring

theorem choice (h : branch a b t) (hb : b ≠ 0) (hc : 1-a-b ≠ 0) :
    (V a b-(D a b)^2).derivative.eval t ≠ 0 ∨
    (V a b-(D a b*X)^2).derivative.eval t ≠ 0 := by
  have der : (V a b-D a b^2).derivative.eval t =
      2*b*(1-a-b)*(a+(1-a)*t) := by
    simp [V,D,derivative_pow]; ring
  have v : (V a b-(D a b*X)^2).derivative.eval t =
      (V a b-D a b^2).derivative.eval t-2*(1-a-b)^2*t := by
    simp [D,derivative_pow]; ring
  rw [v,der]
  rcases h with ⟨_,rfl⟩|⟨u|u,rfl⟩
  · left
    rw [mul_one,add_sub_cancel]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc) one_ne_zero
  · right
    rw [show a+(1-a)*(-1) = 0 by rw [u]; ring,mul_zero,zero_sub,neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) (by norm_num)
  left
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc)
  intro e
  apply hc
  linear_combination -e/2-u
#print axioms choice
end
end HalfMass
