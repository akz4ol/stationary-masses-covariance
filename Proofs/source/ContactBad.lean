import ContactGrid
open Polynomial Finset HeightCount
namespace TraceSeven.Contact
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
def badSlices (H : ℕ) (P : MassRing) := (slices H).filter fun i => atMass (alpha i) (beta i) P = 0
theorem badSize (H : ℕ) (P : MassRing) (n : P ≠ 0) :
    (badSlices H P).card ≤ (P.leadingCoeff.natDegree + P.natDegree)*H^3 := by
  let T := fun d => (zeroPairs H d P ×ˢ box H).image
    (fun j => (d,j.1.1,j.1.2,j.2))
  have sub : badSlices H P ⊆ (box H).biUnion T := by
    rintro ⟨d,x,y,z⟩ hi
    obtain ⟨l,e⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp l).1
    obtain ⟨b,c⟩ := mem_product.mp b
    obtain ⟨c,f⟩ := mem_product.mp c
    exact mem_biUnion.mpr ⟨d,a,mem_image.mpr ⟨((x,y),z),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨b,c⟩,e⟩,f⟩,rfl⟩⟩
  have ub (d : ℕ) (hd : d ∈ box H) : (T d).card ≤
      (P.leadingCoeff.natDegree + P.natDegree)*H*H := by
    apply card_image_le.trans
    rw [card_product,box_card]
    exact Nat.mul_le_mul_right _ (pairSize H d (Nat.ne_of_gt (mem_Icc.mp hd).1) P n)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ ub).trans
  rw [smul_eq_mul,box_card]
  exact le_of_eq (by ring)
#print axioms badSize
end
end TraceSeven.Contact
