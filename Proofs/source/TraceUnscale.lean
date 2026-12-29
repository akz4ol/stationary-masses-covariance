import TraceBarrier
import TraceScale
open Polynomial
namespace TraceSeven
noncomputable section
variable {F : Type} [Field F] [CharZero F] {p Q : F[X]} {k : ℕ}
theorem repeated (i : Irreducible Q) (a : Q ∣ p) (b : Q ∣ p.derivative) :
    Q*Q ∣ p := by
  obtain ⟨r,rfl⟩ := a
  rw [derivative_mul] at b
  have c : Q ∣ Q.derivative*r := (dvd_add_left (dvd_mul_right Q r.derivative)).mp b
  have e : ¬ Q ∣ Q.derivative := by
    intro x
    have nz := i.natDegree_pos.ne'
    exact (natDegree_derivative_lt nz).not_ge
      (natDegree_le_of_dvd x (derivative_ne_zero.mpr nz))
  exact mul_dvd_mul_left _ ((i.prime.dvd_or_dvd c).resolve_left e)

theorem scaledObstruction {t : F} (ht : t ≠ 0)
    (d : p.natDegree = 7) (kpos : 0 < k) (ks : k ≤ 3)
    (iq : Irreducible Q) (lo : Q.natDegree ≤ 2)
    (dv : Q ∣ (normalized k p).scaleRoots t)
    (simple : ¬Q ∣ ((normalized k p).scaleRoots t).derivative) : ¬Irreducible p := by
  have i := scaleIrred (inv_ne_zero ht) iq
  have a := scaleRoots_dvd (r := t⁻¹) _ _ dv
  rw [← scaleRoots_mul,mul_inv_cancel₀ ht,scaleRoots_one] at a
  apply obstruction d kpos ks i (by rw [natDegree_scaleRoots]; exact lo) a
  intro b
  have e := scaleRoots_dvd (r := t) _ _ (repeated i a b)
  rw [mul_scaleRoots_of_noZeroDivisors,← scaleRoots_mul,inv_mul_cancel₀ ht,scaleRoots_one] at e
  obtain ⟨R,w⟩ := e
  apply simple
  rw [w,mul_assoc,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
#print axioms scaledObstruction
end
end TraceSeven
