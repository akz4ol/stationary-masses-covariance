import RationalValue
import Grid143
open Polynomial PhyLean PhyLean.Reversible GenericSeven PositiveRegion
namespace HilbertLocal
noncomputable section
set_option maxHeartbeats 2000000

theorem ratLaw (v : Fin 5 → ℚ) (h : realPoint v ∈ region) :
    (realize (realPoint v) h).RationalJoint := by
  have a (i) : realPoint v i ∈ BaseQ := IntermediateField.mem_bot.mpr ⟨v i,rfl⟩
  intro i j
  rw [joint]
  fin_cases i <;> fin_cases j
  · exact sub_mem (sub_mem (a 0) (a 2)) (a 3)
  · exact a 2
  · exact a 3
  · exact a 2
  · exact sub_mem (sub_mem (a 1) (a 2)) (a 4)
  · exact a 4
  · exact a 3
  · exact a 4
  · exact sub_mem (sub_mem (sub_mem (sub_mem (one_mem _) (a 0)) (a 1)) (a 3)) (a 4)

def success (D : Reversible 3) : Prop :=
  D.RationalJoint ∧ (∀ i, D.π i ∈ BaseQ) ∧ (∀ i j, D.P i j ∈ BaseQ ∧ 0 < D.P i j) ∧
  D.negativePart < -1 ∧ D.negativePart ∉ D.tangentRoots ∪ D.faceRoots ∧
  (∃ g, D.septic g = 0 ∧ D.mean g = 0 ∧ D.second g = 1 ∧ D.third g ≠ 0 ∧
      (∀ i, g i < D.recoveryMean g) ∧ D.critical D.negativePart (D.recover g)) ∧
  optimumS7 D.negativePart

theorem gridSuccess (n : ℕ) (k : Fin 5 → ℤ) (h : realPoint (grid n k) ∈ region) :
    success (realize (realPoint (grid n k)) h) := by
  let D := realize (realPoint (grid n k)) h
  have r := ratLaw _ h
  obtain ⟨_,ind,low,avoid,crit⟩ := PositiveRegion.interior _ h
  refine ⟨r,D.rat_mass r,fun i j => ⟨D.rat_transition r i j,?_⟩,low,avoid,crit,
    selected D (gridSat n k) (coords _ h).symm ind low⟩
  exact div_pos (h.2.1 i j) (h.1 i)

theorem rationalDense {W : Set U} (hw : IsOpen W) (hn : (W ∩ region).Nonempty) :
    ∃ (u : U) (_ : u ∈ W) (h : u ∈ region), success (realize u h) := by
  obtain ⟨n,k,w,h⟩ := inOpen (hw.inter isOpen_region) hn
  exact ⟨_,w,h,gridSuccess n k h⟩

theorem closureDensity : region ⊆ closure {u : U | ∃ h : u ∈ region, success (realize u h)} := by
  intro x hx
  rw [mem_closure_iff]
  intro W hw xw
  obtain ⟨u,w,h,s⟩ := rationalDense hw ⟨x,xw,hx⟩
  exact ⟨u,w,h,s⟩

theorem everyDenominator {x : U} (n : ℕ)
    (h : Metric.ball x (143/(D n : ℝ)) ⊆ region) :
    let u := realPoint (grid n (roundDown x n))
    dist u x < 143/(D n : ℝ) ∧ ∃ hu : u ∈ region, success (realize u hu) := by
  have d := approximate x n
  have t := h (Metric.mem_ball.mpr d)
  exact ⟨d,t,gridSuccess n _ t⟩

#print axioms rationalDense
#print axioms closureDensity
#print axioms everyDenominator
end
end HilbertLocal
