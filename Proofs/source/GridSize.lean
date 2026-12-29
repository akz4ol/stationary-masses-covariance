import GridSlice
open Polynomial HeightDet FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 1800000

theorem gridLine (p : Grid) : ∃ D : ℕ, ∀ d a b n, LineBound (subGrid d (axis a b n) p) D := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,fun d a b n φ _ _ => ?_⟩
    simp [subGrid]
  | add p r hp hr =>
    obtain ⟨D,hD⟩ := hp
    obtain ⟨E,hE⟩ := hr
    refine ⟨max D E,fun d a b n φ x y => ?_⟩
    rw [map_add,map_add]
    exact (natDegree_add_le _ _).trans (max_le_max (hD d a b n φ x y) (hE d a b n φ x y))
  | mul_X p i hp =>
    obtain ⟨D,hD⟩ := hp
    refine ⟨D+1,fun d a b n φ x y => ?_⟩
    rw [map_mul,map_mul]
    apply natDegree_mul_le.trans (Nat.add_le_add (hD d a b n φ x y) ?_)
    cases i with
    | none => simp [subGrid]
    | some i => fin_cases i <;> simp [subGrid,axis,x,y]

theorem gridSize (g : Grid[X]) :
    ∃ D : ℕ, ∀ d a b n i, LineBound ((rat (g.map (plane d a b n))).coeff i) D := by
  choose B h using fun i => gridLine (g.coeff i)
  refine ⟨g.support.sup B,fun d a b n i φ x y => ?_⟩
  rw [rat,Polynomial.map_map,planeMap,coeff_map]
  by_cases hi : i ∈ g.support
  · exact (h i d a b n φ x y).trans (Finset.le_sup hi)
  rw [notMem_support_iff.mp hi,map_zero,map_zero,natDegree_zero]
  exact Nat.zero_le _

theorem integralCover {k : ℕ} (pos : 1 ≤ k) (small : k ≤ 3) :
    ∃ (g : Grid[X]) (D : ℕ), GridModel (family k) g ∧
      ∀ d a b n : ℕ, d ≠ 0 → ∀ c : ℚ, Mass (a/(d:ℚ)) (b/(d:ℚ)) c →
        n/(d:ℚ) ≠ b/(d:ℚ)*c → Admissible (g.map (plane d a b n)) D := by
  obtain ⟨g,h⟩ := gridModel (famMon k)
  obtain ⟨D,e⟩ := gridSize g
  refine ⟨g,D,h,fun d a b n hd c u hn => ⟨planeIrr h hd u hn small,?_,e d a b n⟩⟩
  rw [planeDegree h hd]
  interval_cases k <;> decide
#print axioms integralCover
end
end TraceSeven
