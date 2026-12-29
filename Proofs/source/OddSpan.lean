import OddContact
open Polynomial
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2200000
variable {A B R D : ℚ[X]} {q : Code}
theorem Frame.notLine (f : Frame A B R) (s : solves A B R D q) (x y : ℚ)
    (h : D = C x*A+C y*B) : False := by
  let T := C (q.u-x^2)*A+C (q.v-2*x*y)*B+C q.w*R
  have e : C (y^2-1)*B^2 = A*T := by
    have z := s.2
    rw [h] at z
    unfold T
    simp only [map_sub,map_pow,map_one,map_mul,map_ofNat]
    linear_combination z
  have dv : A ∣ C (y^2-1) := f.cop.pow_right.dvd_of_dvd_mul_right
    (show A ∣ C (y^2-1)*B^2 from ⟨T,e⟩)
  have n : C (y^2-1) = (0 : ℚ[X]) := by
    by_contra v
    have t := natDegree_le_of_dvd dv v
    rw [natDegree_C] at t
    have := f.low
    omega
  rw [n,zero_mul] at e
  exact s.1 (f.indep _ _ _ ((mul_eq_zero.mp e.symm).resolve_left f.nz)).2.2

theorem Frame.noSubstitute (f : Frame A B R) (s : solves A B R D q)
    (l m h : ℚ) (z : D^2 = B^2+A*(C l*A+C m*B+C h*D)) : False := by
  let a := -h/2
  let b := m/2
  have u : C h = (-2:ℚ[X])*C a := by
    rw [show h = -2*a by unfold a; ring,map_mul,map_neg,map_ofNat]
  have v : C m = (2:ℚ[X])*C b := by
    rw [show m = 2*b by unfold b; ring,map_mul,map_ofNat]
  let F := D+C a*A+B+C b*A
  let G := D+C a*A-(B+C b*A)
  have e : F*G = C (l+a^2-b^2)*A^2 := by
    rw [u,v] at z
    unfold F G
    rw [map_sub,map_add,map_pow,map_pow]
    linear_combination z
  have t := f.cross s a b _ e
  rw [t,map_zero,zero_mul] at e
  rcases mul_eq_zero.mp e with e|e
  · apply f.notLine s (-a-b) (-1)
    rw [map_sub,map_neg,map_neg,map_one]
    unfold F at e
    linear_combination e
  apply f.notLine s (b-a) 1
  rw [map_sub,map_one]
  unfold G at e
  linear_combination e

theorem Frame.notSpan (f : Frame A B R) (s : solves A B R D q)
    (x y z : ℚ) (e : D = C x*A+C y*B+C z*R) : False := by
  by_cases t : z = 0
  · rw [t,map_zero,zero_mul,add_zero] at e
    exact f.notLine s x y e
  let h := q.w/z
  have r : C h*C z = C q.w := by rw [← map_mul,div_mul_cancel₀ _ t]
  apply f.noSubstitute s (q.u-h*x) (q.v-h*y) h
  rw [s.2,e,map_sub,map_sub,map_mul,map_mul]
  linear_combination -A*R*r
#print axioms Frame.notSpan
end
end TraceSeven.Contact
