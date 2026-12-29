import Slice
open HeightCount HilbertLocal PositiveRegion Finset PhyLean.Reversible
namespace HalfMass
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def DegreeBelow (d : ℕ) (u : Point) := ∃ h : realPoint u ∈ region,
  ∃ q, IsGreatest {x | (realize (realPoint u) h).Valid x} q ∧
    IsAlgebraic ℚ q ∧ (minpoly ℚ q).natDegree < d

def exceptions (d H : ℕ) := (points H).filter (DegreeBelow d)

theorem scaledLower :
    ∃ A : ℕ, 0 < A ∧ ∀ n H : ℕ, A*n ≤ H → n^5 ≤ 13*(exceptions 5 H).card := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_region AuditScope.u AuditScope.inside
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kp : (0:ℝ) < k := lt_trans (by positivity) hk
  have kn : 0 < k := by exact_mod_cast kp
  have small : 1/(k:ℝ) < ε := (div_lt_iff₀ kp).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hk)
  refine ⟨1600*k*716,by positivity,fun n H h => (size n).trans
    (Nat.mul_le_mul_left _ (card_le_card_of_injOn (perturb k) ?_ (inj kn)))⟩
  intro x hx
  let p := perturb k x
  have ok : realPoint p ∈ region := hball (Metric.mem_ball.mpr ((near kn hx).trans small))
  have massEq : (realize (realPoint p) ok).HasHalf := by
    refine ⟨2,?_⟩
    change 1 - (p 0 : ℝ) - (p 1 : ℝ) = 1/2
    have ex : (p 0 : ℝ)+(p 1 : ℝ) = 1/2 := by
      simpa [p] using congrArg (algebraMap ℚ ℝ) (half k x)
    linarith
  obtain ⟨q,w,a,b⟩ := (realize (realPoint p) ok).half_degree massEq (ratLaw p ok)
  exact mem_filter.mpr ⟨height kn hx h ok,ok,q,w,a,by omega⟩

theorem lower : ∃ C : ℕ, 0 < C ∧ ∀ H ≥ C, H^5 ≤ C * (exceptions 5 H).card := by
  obtain ⟨A,hA,e⟩ := scaledLower
  have a : A ≤ (2*A)^5 * 13 := by
    have b := Nat.le_self_pow (by decide : 5 ≠ 0) (2*A)
    omega
  refine ⟨(2*A)^5*13,hA.trans_le a,fun H h => ?_⟩
  have hh : H ≤ 2*A*(H/A) := by
    have z := Nat.div_add_mod H A
    have l := Nat.mod_lt H hA
    have l₂ := Nat.mul_le_mul_left A ((Nat.le_div_iff_mul_le hA).mpr (by simpa using a.trans h : 1*A ≤ H))
    rw [mul_assoc]
    omega
  calc
    H^5 ≤ (2*A*(H/A))^5 := Nat.pow_le_pow_left hh _
    _ ≤ _ := by rw [mul_pow,mul_assoc]; exact Nat.mul_le_mul_left _ (e _ H (Nat.mul_div_le _ _))

theorem septicLower : ∃ C : ℕ, 0 < C ∧ ∀ H ≥ C, H^5 ≤ C * (exceptions 7 H).card := by
  obtain ⟨C,h,e⟩ := lower
  refine ⟨C,h,fun H hH => (e H hH).trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro u hu
  obtain ⟨m,t,q,w,a,b⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨m,t,q,w,a,by omega⟩
#print axioms septicLower
end
end HalfMass
