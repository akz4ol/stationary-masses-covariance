import ConicSplit
import QuadStep
namespace NormCount
structure Arc where
  x : ℤ
  y : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
def Arc.atZ (w : Arc) (i : ℤ) : Pair :=
  (w.x+w.a*i^2+w.b*i,w.y+w.c*i^2+w.d*i)
def Arc.regular (w : Arc) := w.a*w.d-w.b*w.c ≠ 0
theorem Arc.inj {w : Arc} (h : w.regular) : Function.Injective w.atZ := by
  intro i j e
  simp only [atZ,Prod.mk.injEq] at e
  apply sub_eq_zero.mp
  unfold regular at h
  apply mul_left_cancel₀ h
  rw [mul_zero]
  linear_combination w.a*e.2-w.c*e.1

namespace Form
def modulus (f : Form) := 2*f.L*f.det
def B (f : Form) := 2*f.L*f.v
def E (f : Form) := -(2*f.L*f.u)
variable {f : Form}
theorem nz (h : f.parabolic) (k : f.det ≠ 0) : f.modulus ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by decide) h.2) k

theorem coords (h : f.parabolic) {p q : Pair} (hp : f.on p) (hq : f.on q) :
    (f.t p-f.t q)*(-f.b*(f.t p+f.t q)+f.B) = f.modulus*(p.1-q.1) ∧
    (f.t p-f.t q)*(f.a*(f.t p+f.t q)+f.E) = f.modulus*(p.2-q.2) := by
  simp only [on,h.1,zero_mul,zero_add,t,y] at hp hq
  unfold t B E modulus det
  constructor
  · linear_combination -f.b*hp+f.b*hq
  linear_combination f.a*hp-f.a*hq

theorem arcReg (h : f.parabolic) (k : f.det ≠ 0)
    {r : ℤ} (nr : r ≠ 0) {w : Arc} {z : ℤ}
    (a : f.modulus*w.a = -f.b*r^2) (b : f.modulus*w.b = r*(2*(-f.b)*z+f.B))
    (c : f.modulus*w.c = f.a*r^2) (d : f.modulus*w.d = r*(2*f.a*z+f.E)) : w.regular := by
  have e : f.modulus^2 * (w.a*w.d-w.b*w.c) = -f.modulus*r^3 := by
    rw [show f.modulus^2 * (w.a*w.d-w.b*w.c) =
      (f.modulus*w.a)*(f.modulus*w.d)-(f.modulus*w.b)*(f.modulus*w.c) by ring,
      a,b,c,d]
    unfold B E modulus det
    ring
  intro zero
  exact (mul_ne_zero (neg_ne_zero.mpr (nz h k)) (pow_ne_zero 3 nr))
    (e.symm.trans (by rw [zero,mul_zero]))
end Form
end NormCount
