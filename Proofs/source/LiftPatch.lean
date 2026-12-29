import LiftDense
open Polynomial Finset NormCount TraceSeven
namespace HeightDet.LiftWeight
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
theorem manyRate {c x m l : ℕ} (a : l ≤ (c+1)*m) (p : 2 ≤ m) :
    l*(x*m^14) ≤ (c+1)*x*m^16 := by
  apply (Nat.mul_le_mul_right _ a).trans
  calc
    _ = (c+1)*x*m^15 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
theorem singleRate (c x m : ℕ) : x*m^16 ≤ (c+1)*x*m^16 :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem thinComponent {P : Bi[X]} {L D H n m E A : ℕ} {S : Finset Triple}
    (ok : Admissible P D) (deg : P.natDegree ≤ L) (a : Ready P H E A S)
    (h : H ≤ n^18) (p : 2 ≤ m) (q : n ≤ m^4)
    (big : ∀ i ≤ 3, Nat.factorial (width (72*E)*i) ≤ m)
    {r : Patch} {F : Q2} (hp : r.1.Prime) (pr : n^7 < r.1)
    (s : paths (locus S r F) n) :
    (S.filter fun u => inPart r F u ∧ ¬dense P S r n m u).card ≤
      (arcRate 902+1)*(rate L D A E+1)*m^16 := by
  let T := S.filter fun u => inPart r F u ∧ ¬dense P S r n m u
  have loc {u} (hu : u ∈ T) : shrink r.1 u ∈ locus S r F :=
    mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩)
  let U (w : Arc) (e : ℕ) := (crowd S r w n e).filter fun u => ¬dense P S r n m u
  have put {u w e} (hu : u ∈ T) (z : ∃ j : ℤ, |j| ≤ 2*(n:ℤ)^e ∧ Arc.atZ w j = shrink r.1 u) :
      u ∈ U w e := by
    obtain ⟨j,b,c⟩ := z
    obtain ⟨hu,⟨o,_⟩,d⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,o,j,b,restore hp o c⟩,d⟩
  change T.card ≤ _
  rcases s with ⟨w,b,c,d,x,y,z⟩|⟨W,b,c,d⟩
  · have sw : shape n r w 3 11 16 := Or.inl ⟨rfl,rfl,rfl,b,c,d,x,y,pr⟩
    have sub : T ⊆ U w 11 := fun _ hu => put hu (z _ (loc hu))
    exact (card_le_card sub).trans ((sparse ok deg a h p q big sw).trans (singleRate _ _ _))
  have sub : T ⊆ W.biUnion fun w => U w 6 := by
    intro u hu
    obtain ⟨w,hw,z⟩ := d _ (loc hu)
    exact mem_biUnion.mpr ⟨w,hw,put hu z⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have step (w) (hw : w ∈ W) : (U w 6).card ≤ (rate L D A E+1)*m^14 :=
    sparse ok deg a h p q big (k := 2) (.inr ⟨rfl,rfl,rfl,c w hw,pr⟩)
  apply (sum_le_card_nsmul _ _ _ step).trans
  rw [smul_eq_mul]
  exact manyRate (pathNumber b q) p
#print axioms thinComponent
end
end HeightDet.LiftWeight
