import PhyLean.Gap
import Mathlib.Tactic.FieldSimp

/-! Positive test vectors for sums of projections with unequal coefficients. -/
open scoped InnerProductSpace
open Finset
namespace PhyLean.Weighted
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def ham (P : ι → E →ₗ[ℂ] E) (w : ι → ℝ) := ∑ i, (w i : ℂ) • P i

theorem energy (P : ι → E →ₗ[ℂ] E) (hp : ∀ i, Gap.Projection (P i))
    (w : ι → ℝ) (x : E) :
    RCLike.re ⟪x, ham P w x⟫_ℂ = ∑ i, w i * ‖P i x‖ ^ 2 := by
  rw [ham, LinearMap.sum_apply, inner_sum, map_sum]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, inner_smul_right, ← (hp i).energy]
  change ((w i : ℂ) * ⟪x, P i x⟫_ℂ).re = w i * (⟪x, P i x⟫_ℂ).re
  simp

/-- A symmetric matrix with nonpositive off-diagonal entries dominates
its row sums as a quadratic form after scaling by a positive vector. -/
theorem comparison (A : ι → ι → ℝ) (sym : ∀ i j, A i j = A j i)
    (off : ∀ i j, i ≠ j → A i j ≤ 0) (u y : ι → ℝ) (hu : ∀ i, 0 < u i) :
    (∑ i, (∑ j, A i j * u j) * u i * y i ^ 2) ≤
      ∑ i, ∑ j, A i j * (u i * y i) * (u j * y j) := by
  let f (i j : ι) := A i j * u j * u i * y i ^ 2
  have pair (i j : ι) : f i j + f j i ≤ 2 * (A i j * (u i * y i) * (u j * y j)) := by
    unfold f
    by_cases h : i = j
    · subst j; exact le_of_eq (by ring)
    rw [sym j i]
    have := mul_nonpos_of_nonpos_of_nonneg (off i j h)
      (mul_nonneg (mul_pos (hu i) (hu j)).le (sq_nonneg (y i - y j)))
    linarith only [this]
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib, ← Finset.mul_sum] at h
  rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from sum_comm] at h
  simp only [Finset.sum_mul]
  unfold f at h
  linarith only [h]

/-- A positive vector u with wᵢ(Au)ᵢ ≥ γuᵢ gives an eigenvalue bound.
Only scalar inequalities remain after checking the local overlaps. -/
theorem gap (P : ι → E →ₗ[ℂ] E) (hp : ∀ i, Gap.Projection (P i))
    (A : ι → ι → ℝ) (sym : ∀ i j, A i j = A j i) (off : ∀ i j, i ≠ j → A i j ≤ 0)
    (cross : ∀ i j x, A i j * ‖P i x‖ * ‖P j x‖ ≤ RCLike.re ⟪P i x, P j x⟫_ℂ)
    (w u : ι → ℝ) (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (g : ℝ)
    (rows : ∀ i, g * u i ≤ w i * ∑ j, A i j * u j) : Gap.PositiveGap (ham P w) g := by
  apply Gap.gap_of_energy
  intro x
  let y (i : ι) := w i * ‖P i x‖ / u i
  have hy (i : ι) : u i * y i = w i * ‖P i x‖ := by
    unfold y
    exact mul_div_cancel₀ _ (hu i).ne'
  rw [energy P hp, Finset.mul_sum]
  refine le_trans ?_ (le_trans (comparison A sym off u y hu) ?_)
  · apply sum_le_sum
    intro i _
    apply le_of_mul_le_mul_left _ (hw i)
    calc
      _ = g * u i * (u i * y i ^ 2) := by
        rw [show g * u i * (u i * y i ^ 2) = g * (u i * y i) ^ 2 by ring, hy]
        ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (rows i) (mul_nonneg (hu i).le (sq_nonneg (y i)))
        linarith only [this]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ham, LinearMap.sum_apply, sum_inner, map_sum]
  apply sum_le_sum
  intro i _
  rw [inner_sum, map_sum]
  apply sum_le_sum
  intro j _
  rw [hy, hy, LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  change _ ≤ ((w i : ℂ) * ((w j : ℂ) * ⟪P i x, P j x⟫_ℂ)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h := mul_le_mul_of_nonneg_left (cross i j x) (mul_pos (hw i) (hw j)).le
  change _ ≤ _ * (⟪P i x, P j x⟫_ℂ).re at h
  linarith only [h]

end
end PhyLean.Weighted
