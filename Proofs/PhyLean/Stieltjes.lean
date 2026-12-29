import PhyLean.InversePositive

open Finset Matrix
namespace PhyLean

/-- A real Stieltjes matrix, allowing disconnected blocks. -/
structure Stieltjes (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  pd : A.PosDef
  off : ∀ i j, i ≠ j → A i j ≤ 0

namespace Stieltjes
noncomputable section
variable {n : ℕ} (S : Stieltjes n) {w u : Fin n → ℝ} {g : ℝ}

theorem inv_nonneg (i l : Fin n) : 0 ≤ S.A⁻¹ i l := by
  let y := fun j => S.A⁻¹ j l
  have act (j : Fin n) : (∑ k, S.A j k * y k) = if j = l then 1 else 0 := by
    change (S.A * S.A⁻¹) j l = _
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp S.pd.isUnit), Matrix.one_apply]
  change 0 ≤ y i
  let x := fun j => min (y j) 0
  by_contra! hi
  have ne : x ≠ 0 := by
    intro h
    have e := congrFun h i
    simp [x, min_eq_left hi.le, hi.ne] at e
  have h : 0 < ∑ j, x j * ∑ k, S.A j k * x k := by
    simpa [dotProduct, mulVec] using S.pd.dotProduct_mulVec_pos ne
  apply (not_le.mpr h)
  apply sum_nonpos
  intro j _
  by_cases hj : 0 ≤ y j
  · simp [x, min_eq_right hj]
  have z : 0 ≤ ∑ k, S.A j k * x k := by
    refine le_trans (b := ∑ k, S.A j k * y k) ?_ ?_
    · rw [act]; split <;> norm_num
    apply sum_le_sum
    intro k _
    by_cases he : j = k
    · subst k; simp [x, min_eq_left (le_of_not_ge hj)]
    exact mul_le_mul_of_nonpos_left (min_le_left _ _) (S.off _ _ he)
  exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) z

def toInversePositive : InversePositive n := ⟨S.A, S.pd, S.inv_nonneg⟩

def p := S.A⁻¹ *ᵥ (fun _ => (1:ℝ))
def mass := ∑ i, S.p i

theorem sym (i j : Fin n) : S.A i j = S.A j i := by
  simpa using S.pd.1.apply j i

theorem row (i : Fin n) : ∑ j, S.A i j * S.p j = 1 := by
  change (S.A *ᵥ S.p) i = 1
  rw [p, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp S.pd.isUnit),
    one_mulVec]

theorem p_nonneg (i : Fin n) : 0 ≤ S.p i := (S.toInversePositive.pos i).le

theorem diag_bound (i : Fin n) : 1 ≤ S.A i i * S.p i := S.toInversePositive.diag_bound i

theorem pos (i : Fin n) : 0 < S.p i := S.toInversePositive.pos i

theorem mass_pos (hn : 0 < n) : 0 < S.mass :=
  sum_pos (fun i _ => S.pos i) ⟨⟨0,hn⟩,mem_univ _⟩

/-- Lower bounds on the generalized Rayleigh quotient. -/
def Lower (w : Fin n → ℝ) (g : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, g * (∑ i, x i ^ 2 / w i) ≤ ∑ i, x i * ∑ j, S.A i j * x j

def gap (w : Fin n → ℝ) := sSup {g | S.Lower w g}

theorem certify (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    (h : ∀ i, g * u i ≤ w i * ∑ j, S.A i j * u j) : S.Lower w g := by
  exact S.toInversePositive.certify hw hu h

theorem gap_spec (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    0 < S.gap w ∧ IsGreatest {g | S.Lower w g} (S.gap w) :=
  S.toInversePositive.gap_spec hn hw

end
end Stieltjes
end PhyLean
