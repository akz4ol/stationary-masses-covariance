import PlaneFiber
import Lower
open HeightCount Finset
namespace TraceSeven.Lattice
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
theorem cloudEq (H d a b : ℕ) :
    (cloud H d a b).card = ∑ z ∈ box H, if valid (d,a,b,z) then
      (planes H (d,a,b,z)).card else 0 := by
  rw [card_eq_sum_card_fiberwise (s := cloud H d a b) (f := Prod.fst) (t := box H)
    (fun _ hi => (mem_product.mp (mem_filter.mp hi).1).1)]
  apply sum_congr rfl
  intro z hz
  by_cases v : valid (d,a,b,z)
  · rw [if_pos v]
    apply card_bij (fun i _ => i.2)
    · rintro ⟨i,w⟩ h
      obtain ⟨m,e⟩ := mem_filter.mp h
      change i = z at e
      subst i
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp m).1).2,(mem_filter.mp m).2.2⟩
    · intro i hi j hj e
      exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e
    · intro w hw
      obtain ⟨x,y⟩ := mem_filter.mp hw
      exact ⟨(z,w),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,x⟩,v,y⟩,rfl⟩,rfl⟩
  rw [if_neg v,card_eq_zero]
  apply eq_empty_of_forall_notMem
  rintro ⟨i,w⟩ h
  obtain ⟨m,e⟩ := mem_filter.mp h
  change i = z at e
  subst i
  exact v (mem_filter.mp m).2.1

theorem planeBound {K H : ℕ} (u : Uniform K) (p : 1 ≤ H) :
    planeTotal H ≤ (2*K+3*(K+2))*H^5 := by
  let B := (2*K+3*(K+2))*H^2
  have e : planeTotal H = ∑ d ∈ box H, ∑ a ∈ box H, ∑ b ∈ box H, (cloud H d a b).card := by
    simp only [planeTotal,slices,sum_filter,sum_product,cloudEq]
  rw [e]
  calc
    _ ≤ ∑ _d ∈ box H, ∑ _a ∈ box H, ∑ _b ∈ box H, B :=
      sum_le_sum (fun _ hd => sum_le_sum (fun _ _ => sum_le_sum (fun _ _ =>
        cloudBound u p (Nat.ne_of_gt (mem_Icc.mp hd).1) _ _)))
    _ = _ := by simp only [sum_const,smul_eq_mul,box_card,B]; ring

theorem sharpOfUniform {K : ℕ} (u : Uniform K) :
    ∃ C H₀ : ℕ, 0 < C ∧ ∀ H ≥ H₀,
      H^5 ≤ C * (HalfMass.exceptions 7 H).card ∧
      (HalfMass.exceptions 7 H).card ≤ C * H^5 := by
  obtain ⟨A,a,f⟩ := HalfMass.septicLower
  obtain ⟨B,D,g⟩ := Contact.planeReduction
  let L := 2*K+3*(K+2)
  refine ⟨A+3*L+B,max A D,by omega,fun H h => ?_⟩
  obtain ⟨l,r⟩ := max_le_iff.mp h
  refine ⟨(f H l).trans (Nat.mul_le_mul_right _ (by omega)),(g H r).trans ?_⟩
  have w : planeTotal H ≤ L*H^5 := planeBound u (a.trans_le l)
  rw [add_mul,add_mul,mul_assoc]
  omega
#print axioms sharpOfUniform
end
end TraceSeven.Lattice
