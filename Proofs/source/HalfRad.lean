import HalfDegree
import Radical
open Polynomial PhyLean.Reversible
namespace LowRad
noncomputable section
set_option maxHeartbeats 1000000

theorem monicFour {f : ℚ[X]} (m : f.Monic) (d : f.natDegree = 4)
    {x : ℂ} (e : aeval x f = 0) : x ∈ R := by
  rw [m.as_sum,d] at e
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add,map_mul,
    map_pow,aeval_X,aeval_C,pow_zero,pow_one,mul_one] at e
  apply quartic (R.algebraMap_mem (f.coeff 3)) (R.algebraMap_mem (f.coeff 2))
    (R.algebraMap_mem (f.coeff 1)) (R.algebraMap_mem (f.coeff 0))
  linear_combination e

theorem degreeFour {x : ℝ} (h : DegreeAtMost 4 x) : (x : ℂ) ∈ solvableByRad ℚ ℂ := by
  let f := minpoly ℚ x
  let g : ℚ[X] := X^(4-f.natDegree)
  have m : f.Monic := minpoly.monic h.1.isIntegral
  have n : g.Monic := monic_X_pow _
  have d : (f*g).natDegree = 4 := by
    rw [natDegree_mul m.ne_zero n.ne_zero,show g.natDegree = 4-f.natDegree from natDegree_X_pow _]
    exact Nat.add_sub_of_le h.2
  apply monicFour (m.mul n) d
  change aeval ((IsScalarTower.toAlgHom ℚ ℝ ℂ) x) (f*g) = 0
  rw [aeval_algHom_apply,map_mul,show aeval x f = 0 from minpoly.aeval ℚ x,zero_mul,map_zero]

theorem sharp (D : PhyLean.Reversible 3) (half : D.HasHalf) (r : D.RationalJoint) :
    ∃ q, IsGreatest {c | D.Valid c} q ∧ DegreeAtMost 4 q ∧
      (q : ℂ) ∈ solvableByRad ℚ ℂ := by
  obtain ⟨q,m,d⟩ := D.half_degree half r
  exact ⟨q,m,d,degreeFour d⟩
#print axioms sharp
end
end LowRad
