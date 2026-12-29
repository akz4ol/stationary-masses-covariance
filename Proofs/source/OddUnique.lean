import OddSpan
open Polynomial
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2200000
variable {A B R D E : ℚ[X]} {q r : Code}

theorem Frame.equalCode (f : Frame A B R) (s : solves A B R D q)
    (t : solves A B R E r) (e : D = E) : q = r := by
  have h := s.2
  rw [e,t.2] at h
  have a := mul_left_cancel₀ f.nz (add_left_cancel h)
  have b := f.indep (r.u-q.u) (r.v-q.v) (r.w-q.w) (by
    simp only [map_sub]
    linear_combination a)
  have i := sub_eq_zero.mp b.1
  have j := sub_eq_zero.mp b.2.1
  have k := sub_eq_zero.mp b.2.2
  cases q; cases r; congr <;> exact Eq.symm (by assumption)

theorem Frame.shiftUnique (f : Frame A B R) (s : solves A B R D q)
    (t : solves A B R E r) {x : ℚ} (e : E-D = C x*A) : q = r := by
  by_cases z : x = 0
  · rw [z,map_zero,zero_mul,sub_eq_zero] at e
    exact f.equalCode s t e.symm
  have h := t.2
  rw [show E = D+C x*A by linear_combination e,add_sq,s.2] at h
  have u : A*(C (2*x)*D) = A*(C (r.u-q.u-x^2)*A+C (r.v-q.v)*B+C (r.w-q.w)*R) := by
    simp only [map_sub,map_pow,map_mul,map_ofNat]
    linear_combination h
  have a := mul_left_cancel₀ f.nz u
  apply (f.notSpan s ((2*x)⁻¹*(r.u-q.u-x^2)) ((2*x)⁻¹*(r.v-q.v)) ((2*x)⁻¹*(r.w-q.w)) ?_).elim
  have b := congrArg (fun y => C (2*x)⁻¹ * y) a
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (by exact mul_ne_zero (by norm_num) z),map_one,one_mul] at b
  rw [b]
  simp only [map_mul,mul_add,mul_assoc]

theorem Frame.divides (f : Frame A B R) (s : solves A B R D q)
    (t : solves A B R E r)
    (same : ∀ z : ACQ, aeval z A = 0 → aeval z D = aeval z E) : A ∣ E-D := by
  have co : IsCoprime A (E+D) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ACQ]
    intro z
    by_contra! h
    have a := same z h.1
    have b := h.2
    rw [map_add,← a] at b
    have d : aeval z D = 0 := by linear_combination b/2
    have l := congrArg (aeval z) s.2
    rw [map_pow,map_add,map_pow,map_mul,h.1,zero_mul,add_zero,d] at l
    have v := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ACQ _ _).mp f.cop z
    exact (v.resolve_left (not_not.mpr h.1)) (by simpa using l.symm)
  apply co.dvd_of_dvd_mul_right
  rw [mul_comm,← sq_sub_sq,t.2,s.2,add_sub_add_left_eq_sub]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
#print axioms Frame.divides
end
end TraceSeven.Contact
