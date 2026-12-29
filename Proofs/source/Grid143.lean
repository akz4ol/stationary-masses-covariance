import Clearing
import Mathlib.Topology.MetricSpace.Pseudo.Pi
open Polynomial
namespace HilbertLocal
noncomputable section
set_option maxHeartbeats 1500000

abbrev realPoint (u : Fin 5 → ℚ) : Fin 5 → ℝ := algebraMap ℚ ℝ ∘ u
def D (n : ℕ) : ℤ := 143*(n : ℤ)+1
def grid (n : ℕ) (k : Fin 5 → ℤ) : Fin 5 → ℚ :=
  fun i => ((base i + 143*k i : ℤ) : ℚ) / (D n : ℚ)

theorem posD (n : ℕ) : 0 < D n := by unfold D; omega

theorem gridSat (n : ℕ) (k : Fin 5 → ℤ) (i : Fin 5) :
    sat (C (grid n k i)) (C (base i)) := by
  refine ⟨D n,C (base i + 143*k i),(posD n).ne',?_,?_,?_⟩
  · intro K _ z f
    simp [D]
    exact Or.inl (by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* K[X]) z)
  · have nd : (D n : ℚ) ≠ 0 := by exact_mod_cast (posD n).ne'
    rw [Polynomial.map_C,← map_mul,grid,mul_div_cancel₀ _ nd]
    simp
  · intro K _ z f
    simp
    exact Or.inl (by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* K[X]) z)

def roundDown (x : Fin 5 → ℝ) (n : ℕ) (i : Fin 5) : ℤ :=
  ⌊(x i * D n - base i)/143⌋

theorem approximate (x : Fin 5 → ℝ) (n : ℕ) :
    dist (realPoint (grid n (roundDown x n))) x < 143 / (D n : ℝ) := by
  have hd : (0:ℝ) < D n := by exact_mod_cast posD n
  rw [dist_pi_lt_iff (by positivity)]
  intro i
  rw [Real.dist_eq,abs_lt]
  have a := Int.floor_le ((x i * D n - base i)/143)
  have b := Int.lt_floor_add_one ((x i * D n - base i)/143)
  change (roundDown x n i : ℝ) ≤ _ at a
  change _ < (roundDown x n i : ℝ) + 1 at b
  have e : realPoint (grid n (roundDown x n)) i =
      ((base i : ℝ) + 143*(roundDown x n i : ℝ))/D n := by
    simp [realPoint,grid]
  rw [e]
  constructor <;> field_simp <;> linarith

theorem inOpen {V : Set (Fin 5 → ℝ)} (hv : IsOpen V) (hne : V.Nonempty) :
    ∃ (n : ℕ) (k : Fin 5 → ℤ), realPoint (grid n k) ∈ V := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hv x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (143/ε)
  refine ⟨n,roundDown x n,hball (Metric.mem_ball.mpr ((approximate x n).trans ?_))⟩
  have hd : (0:ℝ) < D n := by exact_mod_cast posD n
  rw [div_lt_iff₀ hd,mul_comm,← div_lt_iff₀ hε]
  apply hn.trans_le
  unfold D
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]
end
end HilbertLocal
