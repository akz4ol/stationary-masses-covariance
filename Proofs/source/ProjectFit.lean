import SmallKernel
import PlanePrimitive
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2000000
abbrev FitIdx := Fin 45 × Fin 8
def mon {R : Type} [CommRing R] (a b c : R) (i : FitIdx) :=
  a^i.1.val*b^i.2.val*c^(51-i.1.val-i.2.val)
theorem monSize (i : FitIdx) : i.1.val+i.2.val+(51-i.1.val-i.2.val) = 51 := by omega
theorem monBound {x y z : ℤ} {n : ℕ} (a : |x| ≤ (n:ℤ)^3) (b : |y| ≤ (n:ℤ)^3)
    (c : |z| ≤ (n:ℤ)^3) (i : FitIdx) : |mon x y z i| ≤ ((n:ℤ)^3)^51 := by
  rw [mon,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  have h := congrArg (fun k : ℕ => ((n:ℤ)^3)^k) (monSize i)
  simp only [pow_add] at h
  rw [← h]
  gcongr
variable {a b c : ℚ[X]}
theorem monDegree (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 7) (hc : c.natDegree ≤ 7)
    (i : FitIdx) : (mon a b c i).natDegree ≤ 357 := by
  unfold mon
  apply natDegree_mul_le.trans
  apply le_trans (Nat.add_le_add_right (natDegree_mul_le) _)
  simp only [natDegree_pow]
  calc
    _ ≤ i.1.val*7+i.2.val*7+(51-i.1.val-i.2.val)*7 := by gcongr
    _ = _ := by omega

theorem monRelation (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 7) (hc : c.natDegree ≤ 7) :
    ∃ w : FitIdx → ℚ, w ≠ 0 ∧ ∑ i, C (w i)*mon a b c i = 0 := by
  let v := fun (i : FitIdx) (j : Fin 358) => (mon a b c i).coeff j.val
  have dep : ¬LinearIndependent ℚ v := by
    intro e
    have t := e.fintype_card_le_finrank
    simp [FitIdx] at t
  obtain ⟨w,h,i,t⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨w,fun l => t (congrFun l i),?_⟩
  ext j
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero]
  by_cases e : j < 358
  · have u := congrFun h ⟨j,e⟩
    simpa [Finset.sum_apply,v] using u
  apply sum_eq_zero
  intro k _
  rw [coeff_eq_zero_of_natDegree_lt ((monDegree ha hb hc k).trans_lt (by omega)),mul_zero]
#print axioms monRelation
end
end TraceSeven.Projective
