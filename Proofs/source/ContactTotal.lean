import ContactSlopes
import ContactBad
import ContactBoundary
import CurveTotal
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
theorem parabolaBound : ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → parabolaTotal H ≤ C*H^5 := by
  obtain ⟨G,c⟩ := certExists (R := Param) pencil q₀ r₀
  let P := boundary G
  let J := P.leadingCoeff.natDegree + P.natDegree
  let L := (bundle G).natDegree+1
  refine ⟨J*4+L*512,fun H h => ?_⟩
  let bad := fun i : Idx => atMass (alpha i) (beta i) P = 0
  let val := fun i : Idx => (parabolas H i).card
  have u : H+1 ≤ 2*H := by omega
  have b : (∑ i ∈ (slices H).filter bad, val i) ≤ J*4*H^5 := by
    have v (i : Idx) (_ : i ∈ (slices H).filter bad) : val i ≤ (2*H)*(2*H) := by
      apply (card_filter_le _ _).trans
      rw [square,card_product,intervalSize]
      exact Nat.mul_le_mul u u
    apply (sum_le_card_nsmul _ _ _ v).trans
    rw [smul_eq_mul]
    apply (Nat.mul_le_mul_right _ (badSize H P (Check.boundaryNonzero c))).trans
    unfold J
    exact le_of_eq (by ring)
  have g : (∑ i ∈ (slices H).filter (fun i => ¬ bad i), val i) ≤ L*512*H^5 := by
    have v (i : Idx) (hi : i ∈ (slices H).filter (fun i => ¬ bad i)) :
        val i ≤ L*(128*((2*H)*2)) := by
      obtain ⟨l,n⟩ := mem_filter.mp hi
      apply (goodSlice l c n).trans
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u))
    apply (sum_le_card_nsmul _ _ _ v).trans
    rw [smul_eq_mul]
    apply (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (slicesSize H))).trans
    exact le_of_eq (by ring)
  rw [add_mul]
  have t := Nat.add_le_add b g
  rw [sum_filter_add_sum_filter_not] at t
  exact t

theorem planeReduction :
    ∃ B H₀ : ℕ, ∀ H ≥ H₀,
      (HalfMass.exceptions 7 H).card ≤ 3*planeTotal H + B*H^5 := by
  obtain ⟨C,c⟩ := parabolaBound
  obtain ⟨B,D,h⟩ := curveReduction
  refine ⟨3*C+B,max 1 D,fun H x => ?_⟩
  obtain ⟨l,m⟩ := max_le_iff.mp x
  apply (h H m).trans
  rw [add_mul,mul_assoc]
  have e := c H l
  omega
#print axioms parabolaBound
#print axioms planeReduction
end
end TraceSeven.Contact
