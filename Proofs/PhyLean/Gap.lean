import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! Energy estimates for Hamiltonians on complex inner product spaces. -/
open scoped InnerProductSpace
namespace PhyLean.Gap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every strictly positive eigenvalue is at least γ. This does not assume
that zero is an eigenvalue, or make a claim about continuous spectrum. -/
def PositiveGap (H : E →ₗ[ℂ] E) (γ : ℝ) : Prop :=
  ∀ (x : E) (t : ℝ), x ≠ 0 → 0 < t → H x = (t : ℂ) • x → γ ≤ t

/-- Quadratic form version of the finite-size certificate H² ≥ γ H
for self-adjoint H. -/
theorem gap_of_energy {H : E →ₗ[ℂ] E} {γ : ℝ}
    (bound : ∀ x, γ * (RCLike.re ⟪x, H x⟫_ℂ) ≤ ‖H x‖ ^ 2) :
    PositiveGap H γ := by
  intro x t hx ht he
  have h := bound x
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h
  have hreal : RCLike.re (t * (‖x‖ : ℂ) ^ 2) = t * ‖x‖ ^ 2 := by
    change ((t : ℂ) * (‖x‖ : ℂ) ^ 2).re = _
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  erw [hreal] at h
  apply le_of_mul_le_mul_right _ (mul_pos ht (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)))
  nlinarith only [h]

/-- A self-adjoint idempotent. -/
structure Projection (P : E →ₗ[ℂ] E) : Prop where
  symm : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
  idem : ∀ x, P (P x) = P x

theorem Projection.energy {P : E →ₗ[ℂ] E} (p : Projection P) (x : E) :
    (RCLike.re ⟪x, P x⟫_ℂ) = ‖P x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), p.symm, p.idem]

/-- Two local terms may have negative interference, provided it is
controlled relative to their total energy. -/
theorem gap_of_overlap {P Q : E →ₗ[ℂ] E} (p : Projection P) (q : Projection Q)
    (δ : ℝ) (h : ∀ x, -(δ * (‖P x‖ ^ 2 + ‖Q x‖ ^ 2)) ≤
      2 * (RCLike.re ⟪P x, Q x⟫_ℂ)) : PositiveGap (P + Q) (1 - δ) := by
  apply gap_of_energy
  intro x
  rw [LinearMap.add_apply, inner_add_right, map_add, p.energy, q.energy,
    norm_add_sq (𝕜 := ℂ)]
  linarith [h x]

theorem Projection.cross_nonneg {P Q : E →ₗ[ℂ] E} (p : Projection P) (q : Projection Q)
    (comm : ∀ x, P (Q x) = Q (P x)) (x : E) : 0 ≤ RCLike.re ⟪P x, Q x⟫_ℂ := by
  have cross : ⟪P x, Q x⟫_ℂ = ⟪Q (P x), Q (P x)⟫_ℂ := by
    rw [q.symm, q.idem, ← comm, ← p.symm (P x), p.idem]
  rw [cross, inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Two commuting local projectors have no eigenvalue in (0,1). -/
theorem commuting_gap {P Q : E →ₗ[ℂ] E} (p : Projection P) (q : Projection Q)
    (comm : ∀ x, P (Q x) = Q (P x)) : PositiveGap (P + Q) 1 := by
  suffices PositiveGap (P + Q) (1 - 0) by simpa using this
  apply gap_of_overlap p q
  intro x
  simp only [zero_mul, neg_zero]
  exact mul_nonneg (by norm_num) (p.cross_nonneg q comm x)

/-- The lower bound is independent of the number of terms and of the
dimension of the space. A common kernel gives the zero-energy sector. -/
theorem commuting_sum_gap {ι : Type*} (s : Finset ι) (P : ι → E →ₗ[ℂ] E)
    (proj : ∀ i, Projection (P i))
    (comm : ∀ i j x, P i (P j x) = P j (P i x)) :
    PositiveGap (∑ i ∈ s, P i) 1 := by
  apply gap_of_energy
  intro x
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have cross : 0 ≤ RCLike.re ⟪P i x, (∑ j ∈ s, P j) x⟫_ℂ := by
      rw [LinearMap.sum_apply, inner_sum, map_sum]
      exact Finset.sum_nonneg fun j _ => (proj i).cross_nonneg (proj j) (comm i j) x
    rw [Finset.sum_insert hi, LinearMap.add_apply, inner_add_right, map_add,
      (proj i).energy, norm_add_sq (𝕜 := ℂ)]
    linarith only [ih, cross]

/-- A scalar compression controls the interference of two projections.
This is a local certificate that only requires the identity P Q P = c² P. -/
theorem cross_of_compression {P Q : E →ₗ[ℂ] E} (p : Projection P) (q : Projection Q)
    {c : ℝ} (hc : 0 ≤ c) (comp : ∀ x, P (Q (P x)) = ((c ^ 2 : ℝ) : ℂ) • P x)
    (x : E) : -(c * ‖P x‖ * ‖Q x‖) ≤ RCLike.re ⟪P x, Q x⟫_ℂ := by
  have hs : ‖Q (P x)‖ ^ 2 = c ^ 2 * ‖P x‖ ^ 2 := by
    rw [← q.energy, p.symm, comp, inner_smul_right, ← p.energy]
    change (((c ^ 2 : ℝ) : ℂ) * ⟪x, P x⟫_ℂ).re = c ^ 2 * (⟪x, P x⟫_ℂ).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hn : ‖Q (P x)‖ = c * ‖P x‖ := by
    nlinarith [norm_nonneg (Q (P x)), mul_nonneg hc (norm_nonneg (P x))]
  have h := re_inner_le_norm (𝕜 := ℂ) (-(Q (P x))) (Q x)
  rw [inner_neg_left, map_neg, q.symm, q.idem, norm_neg, hn] at h
  linarith only [h]

theorem overlap_of_compression {P Q : E →ₗ[ℂ] E} (p : Projection P) (q : Projection Q)
    {c : ℝ} (hc : 0 ≤ c) (comp : ∀ x, P (Q (P x)) = ((c ^ 2 : ℝ) : ℂ) • P x)
    (x : E) : -(c * (‖P x‖ ^ 2 + ‖Q x‖ ^ 2)) ≤ 2 * RCLike.re ⟪P x, Q x⟫_ℂ := by
  have h := cross_of_compression p q hc comp x
  nlinarith [mul_nonneg hc (sq_nonneg (‖P x‖ - ‖Q x‖))]

end PhyLean.Gap
