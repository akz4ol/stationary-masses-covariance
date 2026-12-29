import Contact
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.Basic
open Polynomial
namespace Sectional
variable {L : Type} [Field L] [IsAlgClosed L]

theorem residual {f : L[X]} (deg : f.natDegree = 7) (a : f.eval 0 = 0)
    (b : f.derivative.eval 0 = 0) (c : f.derivative.derivative.eval 0 ≠ 0)
    (u : ∀ y, f.eval y = 0 → f.derivative.eval y = 0 → y = 0) :
    ∃ G : L[X], f = X^2 * G ∧ G.natDegree = 5 ∧ G.Separable ∧ G.eval 0 ≠ 0 := by
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr (show f.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,a])
  simp [derivative_mul] at b
  obtain ⟨G, rfl⟩ := X_dvd_iff.mpr (show g.coeff 0 = 0 by rw [coeff_zero_eq_eval_zero,b])
  have n : G ≠ 0 := by intro e; simp [e] at deg
  have nz : G.eval 0 ≠ 0 := by
    intro e
    apply c
    simp [derivative_mul,e]
  refine ⟨G,by rw [sq,mul_assoc],?_,?_,nz⟩
  · rw [natDegree_mul X_ne_zero (mul_ne_zero X_ne_zero n),
      natDegree_mul X_ne_zero n,natDegree_X] at deg
    omega
  · apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L G G.derivative).mpr
    intro y
    change G.eval y ≠ 0 ∨ G.derivative.eval y ≠ 0
    by_contra! h
    have eq := u y (by simp [h.1]) (by simp [derivative_mul,h.1,h.2])
    exact nz (eq ▸ h.1)

omit [IsAlgClosed L] in
theorem diffShift (s : L) (f : L[X]) :
    derivative (taylor s f) = taylor s (derivative f) := by
  simp [taylor_apply,derivative_comp]

theorem shifted {f : L[X]} {s : L} (deg : f.natDegree = 7) (a : f.eval s = 0)
    (b : f.derivative.eval s = 0) (c : f.derivative.derivative.eval s ≠ 0)
    (u : ∀ y, f.eval y = 0 → f.derivative.eval y = 0 → y = s) :
    ∃ G : L[X], taylor s f = X^2 * G ∧ G.natDegree = 5 ∧ G.Separable ∧ G.eval 0 ≠ 0 := by
  apply residual
  · rw [natDegree_taylor,deg]
  · rw [taylor_eval,zero_add,a]
  · rw [diffShift,taylor_eval,zero_add,b]
  · rw [diffShift,diffShift,taylor_eval,zero_add]; exact c
  · intro y h g
    rw [taylor_eval] at h
    rw [diffShift,taylor_eval] at g
    exact add_right_cancel ((u _ h g).trans (zero_add s).symm)
end Sectional
