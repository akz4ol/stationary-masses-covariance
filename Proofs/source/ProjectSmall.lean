import ProjectFit
import ProjectPrimes
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2400000
variable {a b c : ℚ[X]}
def Point (a b c : ℚ[X]) (x y z : ℤ) :=
  ∃ t s : ACQ, s ≠ 0 ∧ (x:ACQ) = s*aeval t a ∧ (y:ACQ) = s*aeval t b ∧
    (z:ACQ) = s*aeval t c
theorem monPoint {x y z : ℤ} (u : Point a b c x y z) (w : FitIdx → ℚ)
    (h : ∑ i, C (w i)*mon a b c i = 0) :
    ∑ i, ((mon x y z i : ℤ):ℚ)*w i = 0 := by
  obtain ⟨t,s,_,e,f,g⟩ := u
  apply (algebraMap ℚ ACQ).injective
  rw [map_zero,map_sum]
  have d := congrArg (aeval t) h
  rw [map_sum,map_zero] at d
  conv_rhs => rw [← mul_zero (s^51),← d,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [mon,map_mul,map_pow,map_intCast,aeval_C,Int.cast_mul,Int.cast_pow,e,f,g,mul_pow]
  have r := congrArg (fun k : ℕ => s^k) (monSize i)
  simp only [pow_add] at r
  rw [← r]
  ring

def exponent := 1+3*51*360
theorem fitCurve {I : Type} {S : Finset I} {x y z : I → ℤ} {n : ℕ}
    (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 7) (hc : c.natDegree ≤ 7)
    (pts : ∀ i ∈ S, Point a b c (x i) (y i) (z i))
    (hn : Nat.factorial 360 ≤ n)
    (hx : ∀ i ∈ S, |x i| ≤ (n:ℤ)^3) (hy : ∀ i ∈ S, |y i| ≤ (n:ℤ)^3)
    (hz : ∀ i ∈ S, |z i| ≤ (n:ℤ)^3) :
    ∃ w : FitIdx → ℤ, w ≠ 0 ∧ (∀ i, |w i| ≤ (n:ℤ)^exponent) ∧
      ∀ i ∈ S, ∑ j, mon (x i) (y i) (z i) j*w j = 0 := by
  let v := fun i : ↥S => mon (x i) (y i) (z i)
  have pos : (1:ℤ) ≤ n := by exact_mod_cast (Nat.factorial_pos _).trans_le hn
  obtain ⟨u,nu,rel⟩ := monRelation ha hb hc
  obtain ⟨w,e,m,h⟩ := smallKernel v (B := ((n:ℤ)^3)^51) (one_le_pow₀ (one_le_pow₀ pos))
    (fun i => monBound (hx i i.property) (hy i i.property) (hz i i.property)) u nu
    (fun i => monPoint (pts i i.property) u rel)
  refine ⟨w,e,fun i => (m i).trans ?_,fun i hi => h ⟨i,hi⟩⟩
  have t : Fintype.card FitIdx = 360 := by simp [FitIdx]
  rw [t,exponent,pow_add,pow_one,pow_mul,pow_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
#print axioms fitCurve
end
end TraceSeven.Projective
