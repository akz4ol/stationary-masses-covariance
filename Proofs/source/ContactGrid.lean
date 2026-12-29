import ContactFamily
open Polynomial Finset HeightCount
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1800000
def lineZeros (H d : ℕ) (P : ℚ[X]) := (box H).filter fun j : ℕ => P.eval (j/(d:ℚ)) = 0
theorem lineSize (H d : ℕ) (hd : d ≠ 0) (P : ℚ[X]) (n : P ≠ 0) :
    (lineZeros H d P).card ≤ P.natDegree := by
  let f := fun j : ℕ => (j:ℚ)/(d:ℚ)
  have u : Function.Injective f := by
    intro i j h
    exact_mod_cast (div_left_inj' (by exact_mod_cast hd : (d:ℚ) ≠ 0)).mp h
  have s : (lineZeros H d P).image f ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots n).mpr (mem_filter.mp hj).2)
  rw [← card_image_of_injective _ u]
  exact (card_le_card s).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
def zeroPairs (H d : ℕ) (P : MassRing) :=
  (box H ×ˢ box H).filter fun ij => atMass (ij.1/(d:ℚ)) (ij.2/(d:ℚ)) P = 0
theorem pairSize (H d : ℕ) (hd : d ≠ 0) (P : MassRing) (n : P ≠ 0) :
    (zeroPairs H d P).card ≤ (P.leadingCoeff.natDegree + P.natDegree)*H := by
  let L := P.leadingCoeff.map (Int.castRingHom ℚ)
  let A := lineZeros H d L
  let T := fun i : ℕ => P.map (atFirst (i/(d:ℚ)))
  let B := fun i : ℕ => (lineZeros H d (T i)).image (fun j => (i,j))
  have la : A.card ≤ P.leadingCoeff.natDegree :=
    (lineSize H d hd L (by
      intro e
      apply leadingCoeff_ne_zero.mpr n
      apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
      rw [Polynomial.map_zero]; exact e)).trans natDegree_map_le
  have ub (i : ℕ) (hi : i ∈ box H \ A) : (B i).card ≤ P.natDegree := by
    have nz : T i ≠ 0 := by
      intro e
      apply (mem_sdiff.mp hi).2
      refine mem_filter.mpr ⟨(mem_sdiff.mp hi).1,?_⟩
      unfold L
      rw [eval_map]
      change atFirst (i/(d:ℚ)) (P.coeff P.natDegree) = 0
      rw [← coeff_map,show P.map (atFirst (i/(d:ℚ))) = 0 from e,coeff_zero]
    exact card_image_le.trans ((lineSize H d hd _ nz).trans natDegree_map_le)
  have sub : zeroPairs H d P ⊆ (A ×ˢ box H) ∪ (box H \ A).biUnion B := by
    rintro ⟨i,j⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨x,y⟩ := mem_product.mp m
    by_cases z : i ∈ A
    · exact mem_union_left _ (mem_product.mpr ⟨z,y⟩)
    refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨x,z⟩,
      mem_image.mpr ⟨j,mem_filter.mpr ⟨y,?_⟩,rfl⟩⟩)
    unfold T
    rw [eval_map]; exact e
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_product,box_card,add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ la)
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ ub).trans
  rw [smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans (box_card H).le)
#print axioms pairSize
end
end TraceSeven.Contact
