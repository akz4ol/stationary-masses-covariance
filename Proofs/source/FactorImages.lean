import Transfer
open GenericSeven HeightCount HilbertLocal Polynomial Finset
namespace HalfMass
noncomputable section
open scoped Classical

def imageAt (k H : ℕ) := (points H).filter fun u =>
  (chart u).natDegree = 7 ∧ ∃ g : ℚ[X], g.Monic ∧ g.natDegree = k ∧ g ∣ chart u

theorem imageUnion (H : ℕ) :
    reducibles H = imageAt 1 H ∪ imageAt 2 H ∪ imageAt 3 H := by
  ext u
  by_cases h : u ∈ points H ∧ (chart u).natDegree = 7
  · obtain ⟨m,d⟩ := h
    have n : chart u ≠ 0 := by intro z; simp [z] at d
    have v : ¬ IsUnit (chart u) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree n,d]
      decide
    simp only [reducibles,imageAt,mem_filter,m,mem_union,true_and,
      Polynomial.irreducible_iff_lt_natDegree_lt n v,d,mem_Ioc]
    push Not
    constructor
    · rintro ⟨g,a,⟨b,c⟩,e⟩
      rcases (show g.natDegree = 1 ∨ g.natDegree = 2 ∨ g.natDegree = 3 by omega) with z|z|z
      · exact Or.inl (Or.inl ⟨g,a,z,e⟩)
      · exact Or.inl (Or.inr ⟨g,a,z,e⟩)
      · exact Or.inr ⟨g,a,z,e⟩
    · rintro ((⟨g,a,b,e⟩|⟨g,a,b,e⟩)|⟨g,a,b,e⟩) <;> exact ⟨g,a,by omega,e⟩
  · simp only [reducibles,imageAt,mem_filter,mem_union]
    tauto

theorem threeImages (H : ℕ) :
    (exceptions 7 H).card ≤ (imageAt 1 H).card + (imageAt 2 H).card +
      (imageAt 3 H).card + boundary.totalDegree * H^5 := by
  have e := reduce H
  rw [imageUnion] at e
  exact e.trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _)
end
end HalfMass
