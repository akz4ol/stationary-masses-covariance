import ContactTotal
open Finset
namespace TraceSeven.Lattice
def Primitive (a b c : ℤ) := ∃ u v w : ℤ, a*u+b*v+c*w=1
variable {a b c : ℤ}
set_option maxHeartbeats 1800000
theorem steps (pr : Primitive a b c) (nc : c ≠ 0) :
    ∃ g k : ℕ, g*k = c.natAbs ∧ ∀ x y z : ℤ, a*x+b*y+c*z=0 →
      (y = 0 → (k:ℤ) ∣ x) ∧ (g:ℤ) ∣ y := by
  let g := Int.gcd a c
  obtain ⟨s,hs⟩ := (show (g:ℤ) ∣ a from Int.gcd_dvd_left _ _)
  obtain ⟨t,ht⟩ := (show (g:ℤ) ∣ c from Int.gcd_dvd_right _ _)
  have ng : (g:ℤ) ≠ 0 := by intro e; simp [e,nc] at ht
  obtain ⟨u,v,w,e⟩ := pr
  refine ⟨g,t.natAbs,by rw [ht,Int.natAbs_mul,Int.natAbs_natCast],?_⟩
  intro x y z h
  have dy : (g:ℤ) ∣ y := by
    refine ⟨s*(u*y-v*x)+t*(w*y-v*z),?_⟩
    rw [hs,ht] at h e
    linear_combination v*h-y*e
  refine ⟨?_,dy⟩
  have yz : y = 0 → c ∣ (g:ℤ)*x := by
    intro ey
    have w₁ : c ∣ a*x := by
      rw [ey,mul_zero,add_zero] at h
      exact ⟨-z,by linear_combination h⟩
    rw [show (g:ℤ) = _ from Int.gcd_eq_gcd_ab a c,add_mul,mul_right_comm a]
    exact dvd_add (dvd_mul_of_dvd_left w₁ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  intro ey
  obtain ⟨j,hj⟩ := yz ey
  rw [ht,mul_assoc] at hj
  rw [Int.natCast_natAbs,abs_dvd]
  exact ⟨j,mul_left_cancel₀ ng hj⟩
#print axioms steps
end TraceSeven.Lattice
