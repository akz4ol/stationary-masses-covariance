import ContactFrame
import ContactPoints
open Polynomial NormCount Finset
namespace TraceSeven.Contact
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {i : Idx} {H : ℕ}
def onAxis (i : Idx) (t : Axis) (H : ℕ) :=
  (square H).filter fun v => ∃ q, hasCode i t q ∧ incident i t q v

theorem oneAxis (hi : i ∈ slices H) (h : Regular (U i) (V i)) (t : Axis) :
    (onAxis i t H).card ≤ 128*((H+1)*2) := by
  obtain ⟨m,l⟩ := mem_filter.mp hi
  have p := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp m).1).1
  obtain ⟨T,b,f⟩ := codeBound (frameAxis l h t)
  let S := T.filter fun q => q.w ≠ 0
  have sub : onAxis i t H ⊆ S.biUnion (arcPoints H i t) := by
    intro v hv
    obtain ⟨x,q,⟨D,s⟩,o⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨f q D s,s.1⟩,mem_filter.mpr ⟨x,o⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ (fun q hq => arcBound p (mem_filter.mp hq).2)).trans
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans b)

theorem sliceBound (hi : i ∈ slices H) (h : Regular (U i) (V i))
    (T : Finset ℚ) (dirs : ∀ t q, hasCode i (some t) q → t ∈ T) :
    (parabolas H i).card ≤ (T.card+1)*(128*((H+1)*2)) := by
  let S : Finset Axis := insert none (T.image some)
  have sub : parabolas H i ⊆ S.biUnion fun t => onAxis i t H := by
    intro v hv
    obtain ⟨t,q,x,o⟩ := covered hi hv
    refine mem_biUnion.mpr ⟨t,?_,mem_filter.mpr ⟨(mem_filter.mp hv).1,q,x,o⟩⟩
    cases t with
    | none => exact mem_insert_self _ _
    | some s => exact mem_insert_of_mem (mem_image_of_mem _ (dirs s q x))
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ (fun t _ => oneAxis hi h t)).trans
  exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
#print axioms sliceBound
end
end TraceSeven.Contact
