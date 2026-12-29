import Lower
import Transfer
open HeightCount HilbertLocal PositiveRegion Finset PhyLean.Reversible
namespace HalfMass
noncomputable section
open scoped Classical

def sliceCount (V : Set U) (H : ℕ) :=
  (exceptions 5 H).filter fun u => realPoint u ∈ V ∧ u 0 + u 1 = 1/2

variable (V : Set U) (hv : IsOpen V) (mem : AuditScope.u ∈ V)
include hv mem in
theorem scaledLocal :
    ∃ A : ℕ, 0 < A ∧ ∀ n H : ℕ, A*n ≤ H → n^5 ≤ 13*(sliceCount V H).card := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (isOpen_region.inter hv) AuditScope.u ⟨AuditScope.inside,mem⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kp : (0:ℝ) < k := lt_trans (by positivity) hk
  have kn : 0 < k := by exact_mod_cast kp
  have small : 1/(k:ℝ) < ε := (div_lt_iff₀ kp).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hk)
  refine ⟨1600*k*716,by positivity,fun n H h => (size n).trans
    (Nat.mul_le_mul_left _ (card_le_card_of_injOn (perturb k) ?_ (inj kn)))⟩
  intro x hx
  let p := perturb k x
  have both : realPoint p ∈ region ∩ V := hball (Metric.mem_ball.mpr ((near kn hx).trans small))
  have ok := both.1
  have massEq : (realize (realPoint p) ok).HasHalf := by
    refine ⟨2,?_⟩
    change 1 - (p 0 : ℝ) - (p 1 : ℝ) = 1/2
    have ex : (p 0 : ℝ)+(p 1 : ℝ) = 1/2 := by
      simpa [p] using congrArg (algebraMap ℚ ℝ) (half k x)
    linarith
  obtain ⟨q,w,a,b⟩ := (realize (realPoint p) ok).half_degree massEq (ratLaw p ok)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨height kn hx h ok,ok,q,w,a,by omega⟩,both.2,half k x⟩

include hv mem in
theorem localLower : ∃ C : ℕ, 0 < C ∧ ∀ H ≥ C, H^5 ≤ C * (sliceCount V H).card := by
  obtain ⟨A,hA,e⟩ := scaledLocal V hv mem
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


def plane : Param := MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C (1/2)

theorem localUpper (H : ℕ) : (sliceCount V H).card ≤ H^5 := by
  have ne : plane ≠ 0 := by
    intro e
    have h := congrArg (MvPolynomial.eval (0 : Point)) e
    norm_num [plane] at h
  have d : plane.totalDegree ≤ 1 := by
    unfold plane
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · simp
  have sub : sliceCount V H ⊆ (points H).filter (fun u => MvPolynomial.eval u plane = 0) := by
    intro u hu
    obtain ⟨h,_,e⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,by simp [plane,e]⟩
  exact (card_le_card sub).trans ((hypersurface ne H).trans (by simpa using Nat.mul_le_mul_right (H^5) d))

include hv mem in
theorem localTheta : ∃ C : ℕ, 0 < C ∧ ∀ H ≥ C,
    H^5 ≤ C * (sliceCount V H).card ∧ (sliceCount V H).card ≤ H^5 := by
  obtain ⟨C,h,e⟩ := localLower V hv mem
  exact ⟨C,h,fun H b => ⟨e H b,localUpper V H⟩⟩
#print axioms localTheta
end
end HalfMass
