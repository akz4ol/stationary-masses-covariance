import OddContact
open Polynomial
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2400000
def curve (l m n x y z : ℚ) : Code :=
  ⟨(m^2-4*l*x)*(n⁻¹)^2,(2*m*n-4*l*y)*(n⁻¹)^2,(-4*l*z)*(n⁻¹)^2⟩

def onCurve (q : Code) (x y z : ℚ) :=
  4*(q.u*z-q.w*x)*z = (q.v*z-q.w*y)^2

theorem through (l m n x y z j : ℚ) (v : n ≠ 0) :
    onCurve (curve l m n x y z) (l*j^2+m*j+x) (n*j+y) z := by
  unfold onCurve curve
  dsimp only
  field_simp
  ring

theorem rescale {l m n x y z : ℚ} {A B R : ℚ[X]} (a : l ≠ 0) (b : n ≠ 0) (c : z ≠ 0)
    (s : squareDisc (C l*A) (C m*A+C n*B) (C x*A+C y*B+C z*R)) :
    ∃ D, solves A B R D (curve l m n x y z) := by
  obtain ⟨D,e⟩ := s
  refine ⟨C n⁻¹*D,?_,?_⟩
  · simp only [curve]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) a) c)
      (pow_ne_zero 2 (inv_ne_zero b))
  have t : C n⁻¹ * C n = (1:ℚ[X]) := by rw [← map_mul,inv_mul_cancel₀ b,map_one]
  have u : (C n⁻¹)^2 * (C n)^2 = (1:ℚ[X]) := by rw [← mul_pow,t,one_pow]
  simp only [curve,mul_pow,e,map_mul,map_sub,map_neg,map_pow,map_ofNat]
  linear_combination B^2*u
#print axioms rescale
end
end TraceSeven.Contact
