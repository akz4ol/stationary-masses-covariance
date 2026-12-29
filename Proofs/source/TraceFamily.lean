import TraceRoot
import OpenImages
open Polynomial Finset GenericSeven HeightCount HilbertLocal HalfMass
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def family (k : ℕ) := equation k HeightCount.normalized
theorem famMon (k : ℕ) : (family k).Monic := monicEq _ _
theorem famDegree (k : ℕ) : (family k).natDegree = Nat.choose 7 k := degreeEq _ _

theorem transportEq {F : Type} [Field F] (k : ℕ) (f : A →+* F)
    (d : (universal.map f).natDegree = 7) :
    (family k).map f = normalized k (universal.map f) := by
  have nz : f universal.leadingCoeff ≠ 0 := by
    intro h
    have l := natDegree_map_lt' (p := universal) (f := f) h (by rw [dU]; decide)
    rw [d,dU] at l
    exact (lt_irrefl _) l
  rw [family,eqMap,HeightCount.normalized,← integralNormalization_map _ _ nz,normalized]

theorem famIrred {k : ℕ} (small : k ≤ 3) : Irreducible ((family k).map inc) := by
  rw [transportEq k inc GenericSeven.degree]
  exact normalizedIrred GenericSeven.degree lower5040 small

theorem famDisc {k : ℕ} (small : k ≤ 3) : disc (family k) ≠ 0 := by
  have nz : inc (disc (family k)) ≠ 0 := by
    rw [disc,← resultant_map_map,← derivative_map,← (famMon k).natDegree_map inc,
      ← natDegree_derivative,← isUnit_iff_ne_zero,
      isUnit_resultant_iff_isCoprime ((famMon k).map _)]
    exact (famIrred small).separable
  exact fun e => nz (by rw [e,map_zero])

theorem famRoot {k H : ℕ} {u : Point} (h : u ∈ openImage k H) :
    ∃ a : ℚ, (special (family k) u).eval a = 0 := by
  obtain ⟨i,sep⟩ := mem_filter.mp h
  obtain ⟨_,d,g,_,rfl,dv⟩ := mem_filter.mp i
  have a : universal.map (atQ u) = chart u := by rw [universal,maps]; simp [atQ,Function.comp_def]
  rw [special,transportEq _ _ (a.symm ▸ d : (universal.map (atQ u)).natDegree = 7),a]
  exact fromFactor d sep dv
#print axioms famRoot
#print axioms famDisc
end
end TraceSeven
