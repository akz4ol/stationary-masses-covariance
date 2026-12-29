import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Derivative
open Polynomial
namespace TraceSeven
variable {F : Type} [Field F] {s a : F} {p : F[X]}
theorem unitScale (s : F) (h : IsUnit p) : IsUnit (p.scaleRoots s) := by
  rw [isUnit_iff_dvd_one] at h ⊢
  simpa only [one_scaleRoots] using scaleRoots_dvd (r := s) p 1 h

theorem scaleIrred (hs : s ≠ 0) (h : Irreducible p) :
    Irreducible (p.scaleRoots s) := by
  have back : ∀ f : F[X], (f.scaleRoots s).scaleRoots s⁻¹ = f := by
    intro f
    rw [← scaleRoots_mul,mul_inv_cancel₀ hs,scaleRoots_one]
  constructor
  · intro u
    exact h.not_isUnit (by simpa only [back] using unitScale s⁻¹ u)
  intro f g e
  have r := congrArg (fun q : F[X] => q.scaleRoots s⁻¹) e
  rw [back,mul_scaleRoots_of_noZeroDivisors] at r
  have rev (q : F[X]) (u : IsUnit (q.scaleRoots s⁻¹)) : IsUnit q := by
    simpa only [← scaleRoots_mul,inv_mul_cancel₀ hs,scaleRoots_one] using unitScale s u
  exact (h.isUnit_or_isUnit r).imp (rev f) (rev g)

theorem scaleSimple (hs : s ≠ 0) (ha : p.eval a = 0) (h : p.derivative.eval a ≠ 0) :
    (p.scaleRoots s).eval (s*a) = 0 ∧ (p.scaleRoots s).derivative.eval (s*a) ≠ 0 := by
  refine ⟨by rw [scaleRoots_eval_mul,ha,mul_zero],?_⟩
  obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from ha)
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
    one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at h
  rw [mul_scaleRoots_of_noZeroDivisors,X_sub_C_scaleRoots,mul_comm a s]
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
    one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,
    scaleRoots_eval_mul]
  exact mul_ne_zero (pow_ne_zero _ hs) h
end TraceSeven
