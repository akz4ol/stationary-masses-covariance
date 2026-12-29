import TraceCount
import FixedChart
open HeightCount GenericSeven FixedMass Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

def badEq {R : Type} [CommRing R] (u : Fin 5 → R) : R :=
  let a := u 0
  let b := u 1
  let c := 1-a-b
  a*b*c*(a+b)*(b+c)*(c+a)*(2*a-1)*(2*b-1)*(2*c-1)*(u 4-b*c)

def excluded : A := badEq MvPolynomial.X
theorem excludedEval (u : Point) : MvPolynomial.eval u excluded = badEq u := by
  simp [excluded,badEq]

theorem excludedNe : excluded ≠ 0 := by
  intro e
  have t := excludedEval (fun _ => 2)
  rw [e,map_zero] at t
  norm_num [badEq] at t

def ordinary (a b n : ℚ) := Mass a b (1-a-b) ∧ n ≠ b*(1-a-b)

theorem ordinaryOfEval {u : Point} (h : MvPolynomial.eval u excluded ≠ 0) :
    ordinary (u 0) (u 1) (u 4) := by
  rw [excludedEval] at h
  simp only [badEq,ne_eq,mul_eq_zero,not_or,sub_eq_zero] at h
  unfold ordinary
  constructor
  · constructor
    · ring
    all_goals simp only [ne_eq,sub_eq_zero]; tauto
  exact h.2

def regularSet (k H : ℕ) := (simpleSet k H).filter fun u => ordinary (u 0) (u 1) (u 4)

theorem badCount (k H : ℕ) :
    (simpleSet k H).card ≤ (regularSet k H).card + excluded.totalDegree * H^5 := by
  let bad := (points H).filter fun v => MvPolynomial.eval v excluded = 0
  have b : bad.card ≤ excluded.totalDegree * H^5 := hypersurface excludedNe H
  refine le_trans (card_le_card (t := regularSet k H ∪ bad) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left b _))
  intro u h
  by_cases z : MvPolynomial.eval u excluded = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,z⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨h,ordinaryOfEval z⟩)
end
end TraceSeven
