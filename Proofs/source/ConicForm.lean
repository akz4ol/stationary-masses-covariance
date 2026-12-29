import ConicFit
namespace NormCount
structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  u : ℤ
  v : ℤ
  D : ℤ
  L : ℤ
  K : ℤ

namespace Form
def det (f : Form) := f.a*f.v-f.b*f.u
def t (f : Form) (p : Pair) := f.a*p.1+f.b*p.2+f.c
def y (f : Form) (p : Pair) := f.u*p.1+f.v*p.2
def on (f : Form) (p : Pair) := f.t p ^ 2 = f.D*f.y p ^ 2 + 2*f.L*f.y p + f.K
def M (f : Form) := f.L^2-f.D*f.K
def lift (f : Form) (p : Pair) : Pair := (f.D*f.y p + f.L,f.t p)
def special (f : Form) := f.D = 0 ∨ f.M = 0

theorem liftNorm {f : Form} {p : Pair} (h : f.on p) : norm f.D (f.lift p) = f.M := by
  unfold norm dot lift M
  dsimp only
  unfold on at h
  linear_combination -f.D*h

theorem inj {f : Form} (h : f.det ≠ 0) {p q : Pair}
    (a : f.t p = f.t q) (b : f.y p = f.y q) : p = q := by
  unfold t at a
  unfold y at b
  unfold det at h
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ h
    rw [mul_zero]
    linear_combination f.v*a - f.b*b
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ h
  rw [mul_zero]
  linear_combination f.a*b - f.u*a

theorem liftInj {f : Form} (h : f.det ≠ 0) (d : f.D ≠ 0) : Function.Injective f.lift := by
  intro p q e
  simp only [lift,Prod.mk.injEq,add_left_inj] at e
  exact inj h e.2 (mul_left_cancel₀ d e.1)
end Form

def lead (q : Co) (s : ℤ) := q 0 + q 1*s + q 2*s^2
def mix (q : Co) (s : ℤ) := q 1 + 2*q 2*s
def shift (q : Co) (s : ℤ) := q 3 + q 4*s
def complete (q : Co) (s : ℤ) : Form :=
  let a := lead q s
  let b := mix q s
  let d := shift q s
  ⟨2*a-b*s,b,d,-s,1,b^2-4*a*q 2,b*d-2*a*q 4,d^2-4*a*q 5⟩

theorem completeDet {q : Co} {s : ℤ} (h : lead q s ≠ 0) : (complete q s).det ≠ 0 := by
  have e : (complete q s).det = 2*lead q s := by unfold Form.det complete; dsimp; ring
  rw [e]
  exact mul_ne_zero (by decide) h

set_option maxHeartbeats 2400000 in
theorem completeOn {q : Co} (s : ℤ) {p : Pair} (h : eqn q p.1 p.2 = 0) :
    (complete q s).on p := by
  simp only [Form.on,Form.t,Form.y,complete,lead,mix,shift]
  unfold eqn at h
  linear_combination 4*(q 0+q 1*s+q 2*s^2)*h

theorem chooseSlope (q : Co) :
    (∃ s : ℤ, |s| ≤ 1 ∧ lead q s ≠ 0) ∨ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0) := by
  by_cases h : ∃ s : ℤ, |s| ≤ 1 ∧ lead q s ≠ 0
  · exact .inl h
  push Not at h
  have a := h 0 (by simp)
  have b := h 1 (by simp)
  have c := h (-1) (by simp)
  norm_num [lead] at a b c
  exact .inr ⟨a,by omega,by omega⟩
end NormCount
