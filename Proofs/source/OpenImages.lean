import Stable
import SubsetOrbit
open GenericSeven HeightCount HilbertLocal Polynomial Finset
namespace HalfMass
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

theorem testDisc (v : Point) (d : (chart v).natDegree = 7) :
    atQ v (disc universal) ≠ 0 ↔ (chart v).Separable := by
  have a : universal.map (atQ v) = chart v := by rw [universal,maps]; simp [atQ,Function.comp_def]
  have n : chart v ≠ 0 := by intro z; simp [z] at d
  rw [disc,← resultant_map_map,← derivative_map,a,dU,← d,← natDegree_derivative,
    Ne,resultant_eq_zero_iff]
  simp only [n,ne_eq,not_false_eq_true,true_or,true_and,not_not]
  rfl

theorem discNe : disc universal ≠ 0 := by
  obtain ⟨d,s⟩ := HilbertLocal.full (gridSat 0 0)
  have h := (testDisc (grid 0 0) d).mpr (GenericSeven.irreducible _ d.le s).separable
  exact fun e => h (by rw [e,map_zero])

def openImage (k H : ℕ) := (imageAt k H).filter fun v => (chart v).Separable

theorem openBound (H : ℕ) :
    (exceptions 7 H).card ≤ (openImage 1 H).card + (openImage 2 H).card +
      (openImage 3 H).card + ((disc universal).totalDegree + boundary.totalDegree) * H^5 := by
  let bad := (points H).filter fun v => MvPolynomial.eval v (disc universal) = 0
  have step (k : ℕ) (v : Point) (h : v ∈ imageAt k H) :
      v ∈ openImage k H ∨ v ∈ bad := by
    by_cases s : (chart v).Separable
    · exact .inl (mem_filter.mpr ⟨h,s⟩)
    obtain ⟨m,d,_⟩ := mem_filter.mp h
    exact .inr (mem_filter.mpr ⟨m,not_ne_iff.mp (fun z => s ((testDisc v d).mp z))⟩)
  have sub : reducibles H ⊆ openImage 1 H ∪ openImage 2 H ∪ openImage 3 H ∪ bad := by
    rw [imageUnion]
    intro v h
    simp only [mem_union] at h ⊢
    rcases h with ((h|h)|h) <;> have := step _ _ h <;> tauto
  have b : bad.card ≤ (disc universal).totalDegree * H^5 := hypersurface discNe H
  have t := (card_le_card sub).trans (card_union_le _ _)
  have a := card_union_le (openImage 1 H ∪ openImage 2 H) (openImage 3 H)
  have c := card_union_le (openImage 1 H) (openImage 2 H)
  rw [add_mul]
  have := reduce H
  omega
end
end HalfMass
