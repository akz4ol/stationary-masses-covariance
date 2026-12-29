import TraceFamily
open Polynomial Finset GenericSeven HeightCount HilbertLocal HalfMass
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def simpleAt (k : ℕ) (u : Point) := ∃ a : ℚ, (special (family k) u).eval a = 0 ∧
    (special (family k) u).derivative.eval a ≠ 0
def simpleSet (k H : ℕ) := (points H).filter (simpleAt k)

theorem simpleCount {k : ℕ} (small : k ≤ 3) (H : ℕ) :
    (openImage k H).card ≤ (simpleSet k H).card + (disc (family k)).totalDegree * H^5 := by
  let bad := (points H).filter fun v => MvPolynomial.eval v (disc (family k)) = 0
  have bound : bad.card ≤ (disc (family k)).totalDegree * H^5 := hypersurface (famDisc small) H
  refine le_trans (card_le_card (t := simpleSet k H ∪ bad) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left bound _))
  intro u h
  have m : u ∈ points H := (mem_filter.mp (mem_filter.mp h).1).1
  by_cases z : atQ u (disc (family k)) = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨m,z⟩)
  obtain ⟨a,ha⟩ := famRoot h
  have sep := (discTest _ (famMon k) u).mp z
  refine mem_union_left _ (mem_filter.mpr ⟨m,a,ha,?_⟩)
  exact sep.eval₂_derivative_ne_zero (RingHom.id ℚ) (x := a) ha

def cost := (disc universal).totalDegree + boundary.totalDegree +
  (disc (family 1)).totalDegree + (disc (family 2)).totalDegree + (disc (family 3)).totalDegree
theorem traceBound (H : ℕ) :
    (exceptions 7 H).card ≤ (simpleSet 1 H).card + (simpleSet 2 H).card +
      (simpleSet 3 H).card + cost * H^5 := by
  have a := openBound H
  have b := simpleCount (k := 1) (by decide) H
  have c := simpleCount (k := 2) (by decide) H
  have d := simpleCount (k := 3) (by decide) H
  unfold cost
  simp only [add_mul] at a ⊢
  omega
#print axioms traceBound
end
end TraceSeven
