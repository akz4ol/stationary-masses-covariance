import OddUnique
open Polynomial
namespace TraceSeven.Contact
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {A B R D E : ℚ[X]} {q r : Code}
theorem Frame.infinity (f : Frame A B R) (s : solves A B R D q)
    (h : A.natDegree < 7) : (D.coeff 7)^2 = (B.coeff 7)^2 := by
  have d := f.bound s
  have b : B.natDegree ≤ 7 := le_trans (le_max_right _ _) f.top.le
  have m : (C q.u*A+C q.v*B+C q.w*R).natDegree ≤ 7 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans h.le) ((natDegree_C_mul_le _ _).trans b)))
      ((natDegree_C_mul_le _ _).trans f.size))
  have e := congrArg (fun P : ℚ[X] => P.coeff (7+7)) s.2
  change (D^2).coeff (7+7) = (B^2 + A*(C q.u*A+C q.v*B+C q.w*R)).coeff (7+7) at e
  rw [sq,sq,coeff_add,coeff_mul_add_eq_of_natDegree_le d d,
    coeff_mul_add_eq_of_natDegree_le b b,coeff_mul_add_eq_of_natDegree_le h.le m,
    coeff_eq_zero_of_natDegree_lt h,zero_mul,add_zero] at e
  simpa only [sq] using e

theorem Frame.sameCode (f : Frame A B R) (s : solves A B R D q) (t : solves A B R E r)
    (same : ∀ z : ACQ, aeval z A = 0 → aeval z D = aeval z E)
    (atTop : A.natDegree < 7 → D.coeff 7 = E.coeff 7) : q = r := by
  obtain ⟨U,h⟩ := f.divides s t same
  have b : (E-D).natDegree ≤ A.natDegree := by
    have d := (natDegree_sub_le E D).trans (max_le (f.bound t) (f.bound s))
    have l := f.low
    by_contra! x
    have z := atTop (by omega)
    have e : (E-D).natDegree = 7 := by omega
    have nz : E-D ≠ 0 := by intro a; simp [a] at e
    have bad := leadingCoeff_ne_zero.mpr nz
    rw [leadingCoeff,e,coeff_sub,z,sub_self] at bad
    contradiction
  have l : U.natDegree = 0 := by
    by_cases n : U = 0
    · simp [n]
    rw [h,natDegree_mul f.nz n] at b
    omega
  apply f.shiftUnique s t (x := U.coeff 0)
  rw [h,← eq_C_of_natDegree_eq_zero l,mul_comm]
#print axioms Frame.sameCode
end
end TraceSeven.Contact
