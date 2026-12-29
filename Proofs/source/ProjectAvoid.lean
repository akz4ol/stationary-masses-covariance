import ProjectScale
open Polynomial Finset Sectional
namespace TraceSeven.Projective
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {a b c : ℚ[X]}
def Free (a b c : ℚ[X]) := ∀ x : ACQ, aeval x a ≠ 0 ∨ aeval x b ≠ 0 ∨ aeval x c ≠ 0
theorem avoidSeven (d : c.natDegree = 7) (h : Free a b c) :
    ∃ t : ℕ, t ≤ 7 ∧ IsCoprime (a+C (t:ℚ)*b) c := by
  have nc : c ≠ 0 := by intro e; simp [e] at d
  let R := (c.rootSet ACQ).toFinset
  let F := R.image fun x => -aeval x a / aeval x b
  have s : F.card ≤ 7 := by
    apply card_image_le.trans
    rw [show R = (c.rootSet ACQ).toFinset by rfl,Set.toFinset_card,← d]
    rw [Set.fintypeCard_eq_ncard]
    exact ncard_rootSet_le c ACQ
  have g : ∃ t ∈ range 8, (t:ACQ) ∉ F := by
    by_contra! w
    have sub : (range 8).image (fun i : ℕ => (i:ACQ)) ⊆ F := by
      intro x hx
      obtain ⟨i,l,rfl⟩ := mem_image.mp hx
      exact w i l
    have u := (card_le_card sub).trans s
    rw [card_image_of_injective _ (Nat.cast_injective (R := ACQ)),card_range] at u
    contradiction
  obtain ⟨t,l,n⟩ := g
  refine ⟨t,Nat.le_of_lt_succ (mem_range.mp l),?_⟩
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ACQ]
  intro x
  by_contra! u
  obtain ⟨v,z⟩ := u
  rw [map_add,map_mul,aeval_C,map_natCast] at v
  have y : aeval x b ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at v
    exact ((h x).resolve_left (not_not.mpr v)).elim (· e) (· z)
  apply n
  exact mem_image.mpr ⟨x,Set.mem_toFinset.mpr ((mem_rootSet_of_ne nc).mpr z),
    (div_eq_iff y).mpr (neg_eq_of_add_eq_zero_right v)⟩

theorem adaptSeven (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 7) (d : c.natDegree = 7)
    (m : Net3 a b c) (h : Free a b c) :
    ∃ t : ℕ, t ≤ 7 ∧ Chart (a+C (t:ℚ)*b) b c := by
  obtain ⟨t,l,u⟩ := avoidSeven d h
  refine ⟨t,l,d,(natDegree_add_le _ _).trans
    (max_le ha ((natDegree_C_mul_le _ _).trans hb)),hb,u,?_⟩
  intro x y z e
  obtain ⟨i,j,k⟩ := m.free x (x*t+y) z (by rw [map_add,map_mul]; linear_combination e)
  exact ⟨i,by simpa [i] using j,k⟩
#print axioms adaptSeven
end
end TraceSeven.Projective
