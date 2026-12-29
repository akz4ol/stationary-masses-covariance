import LiftPatch
open HeightDet HeightDet.LiftWeight Finset NormCount Polynomial
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
def remSet (P : Bi[X]) (S : Finset Triple) (C : Finset Patch)
    (fs : Patch → Finset Q2) (n m : ℕ) :=
  (lowUnion S C fs).filter fun u => ∃ r ∈ C, u ∈ lowPart S r (fs r) ∧ dense P S r n m u

def sliceCost (k L E A D d : ℕ) := overhead A * Nat.choose 7 k * (2*d) *
  ((arcRate 902+1)*(rate L D A E+1)) * 16^4 * 2^18

theorem gather {H n m : ℕ} (x y z : ℕ) (a : n^18 ≤ 2^18*H) (b : m^4 ≤ 16*n) :
    x*n^14*(y*(z*m^16)) ≤ x*y*z*16^4*2^18*H := by
  calc
    _ = x*n^14*(y*(z*(m^4)^4)) := by ring
    _ ≤ x*n^14*(y*(z*(16*n)^4)) := by gcongr
    _ = x*y*z*16^4*n^18 := by ring
    _ ≤ _ := by rw [mul_assoc _ (2^18)]; exact Nat.mul_le_mul_left _ a

theorem SurfaceData.reducePaths {k H E A D d : ℕ} {g : Grid[X]} {i : Idx}
    {S : Finset Triple} {n m : ℕ} {C : Finset Patch} {fs : Patch → Finset Q2}
    (w : SurfaceData k H E A D g i S n C) (l : LowList S n C fs d)
    (v : ∀ r ∈ C, ∀ F ∈ fs r, TraceSeven.paths (locus S r F) n)
    (p : 2 ≤ m) (q : n ≤ m^4) (b : m^4 ≤ 16*n)
    (big : ∀ j ≤ 3, Nat.factorial (width (72*E)*j) ≤ m) :
    (lowUnion S C fs).card ≤ (remSet (input g i) S C fs n m).card +
      sliceCost k g.natDegree E A D d * H := by
  let R := remSet (input g i) S C fs n m
  let V (r : Patch) (F : Q2) := S.filter fun u =>
    inPart r F u ∧ ¬dense (input g i) S r n m u
  let W (r : Patch) := (fs r).biUnion (V r)
  let z := (arcRate 902+1)*(rate g.natDegree D A E+1)
  have deg : (input g i).natDegree ≤ g.natDegree := natDegree_map_le
  have estimate (r) (hr : r ∈ C) : (W r).card ≤ 2*d*(z*m^16) := by
    have t (F) (hf : F ∈ fs r) : (V r F).card ≤ z*m^16 :=
      thinComponent w.ok deg w.ready w.scale.1 p q big (w.cuts _ hr).1 (w.cuts _ hr).2.1
        (v _ hr _ hf)
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ t).trans
    exact Nat.mul_le_mul_right _ (l r hr).1
  have sub : lowUnion S C fs \ R ⊆ C.biUnion W := by
    intro u hu
    obtain ⟨a,y⟩ := mem_sdiff.mp hu
    obtain ⟨r,hr,o⟩ := mem_biUnion.mp a
    have nd : ¬dense (input g i) S r n m u := fun t =>
      y (mem_filter.mpr ⟨a,r,hr,o,t⟩)
    obtain ⟨hs,F,hf,h⟩ := mem_filter.mp o
    exact mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr ⟨F,hf,mem_filter.mpr ⟨hs,h,nd⟩⟩⟩
  rw [add_comm]
  apply card_le_card_sdiff_add_card.trans
  apply Nat.add_le_add_right
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ estimate).trans
  rw [smul_eq_mul]
  apply (Nat.mul_le_mul_right _ w.num).trans
  exact gather _ _ z w.scale.2 b
#print axioms SurfaceData.reducePaths
end
end TraceSeven
