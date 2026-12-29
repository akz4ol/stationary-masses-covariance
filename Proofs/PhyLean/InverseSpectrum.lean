import PhyLean.MatrixSpectrum
import PhyLean.MatrixSharp

/-! Equivalent largest-eigenvalue formulation for the nonnegative inverse. -/
open Matrix Finset
namespace PhyLean.InversePositive
noncomputable section
variable {n : ℕ} (S : InversePositive n) {w : Fin n → ℝ}

def InverseEigen (w : Fin n → ℝ) (t : ℝ) : Prop :=
  ∃ y : Fin n → ℝ, y ≠ 0 ∧ ∀ i, (S.A⁻¹ *ᵥ y) i = t * w i * y i

theorem greatest (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    IsGreatest {t | S.InverseEigen w t} (1/S.gap w) := by
  have hg := (S.gap_spec hn hw).1
  have det := (isUnit_iff_isUnit_det _).mp S.pd.isUnit
  constructor
  · obtain ⟨x,hx,eq⟩ := (S.least hn hw).1
    let y := S.A *ᵥ x
    have e : S.A⁻¹ *ᵥ y = x := by
      unfold y
      rw [mulVec_mulVec,nonsing_inv_mul _ det,one_mulVec]
    have ne : y ≠ 0 := by
      intro h
      rw [h,mulVec_zero] at e
      exact hx e.symm
    refine ⟨y,ne,?_⟩
    intro i
    have a : y i = S.gap w * x i / w i := eq i
    rw [e,a]
    have hi := hw i
    field_simp
  · rintro t ⟨y,hy,eq⟩
    by_cases ht : 0 < t
    · let x := S.A⁻¹ *ᵥ y
      have e : S.A *ᵥ x = y := by
        unfold x
        rw [mulVec_mulVec,mul_nonsing_inv _ det,one_mulVec]
      have ne : x ≠ 0 := by
        intro h
        rw [h,mulVec_zero] at e
        exact hy e.symm
      have l : S.Eigen w (1/t) := by
        refine ⟨x,ne,?_⟩
        intro i
        change (S.A *ᵥ x) i = 1/t * (S.A⁻¹ *ᵥ y) i / w i
        rw [e,eq]
        have hi := hw i
        field_simp
      exact (le_div_iff₀ hg).mpr (by rw [mul_comm]; exact (le_div_iff₀ ht).mp ((S.least hn hw).2 l))
    exact (le_of_not_gt ht).trans (one_div_pos.mpr hg).le

/-- Bound on the largest eigenvalue, with an arbitrary fixed positive budget. -/
def InverseValid (B K : ℝ) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (∑ i, w i) = B →
    ∀ t, IsGreatest {s | S.InverseEigen w s} t →
      1 + K*(S.dev w (B/S.mass)/B) ≤ B/S.mass*t

theorem inverse_iff (hn : 0 < n) {B K : ℝ} (hB : 0 < B) :
    S.InverseValid B K ↔ S.ValidAt B K := by
  have aux (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
      1 + K*(S.dev w (B/S.mass)/B) ≤ B/S.mass*(1/S.gap w) ↔
      S.gap w * (B + K*S.dev w (B/S.mass)) ≤ B/S.mass*B := by
    have hg := (S.gap_spec hn hw).1
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, le_div_iff₀ hg, add_mul]
    constructor
    · intro h
      have a := mul_le_mul_of_nonneg_right h hB.le
      rw [add_mul,mul_right_comm (_ / B),div_mul_cancel₀ _ hB.ne'] at a
      linarith only [a]
    · intro h
      apply le_of_mul_le_mul_right _ hB
      rw [add_mul,mul_right_comm (_ / B),div_mul_cancel₀ _ hB.ne']
      linarith only [h]
  constructor
  · intro h w hw total
    exact (aux w hw).mp (h w hw total _ (S.greatest hn hw))
  · intro h w hw total t ht
    rw [ht.unique (S.greatest hn hw)]
    exact (aux w hw).mpr (h w hw total)

theorem inverse_sharp (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) :
    IsGreatest {K | S.InverseValid B K} (S.best (S.maxDiag (by omega))) := by
  have hp : 0 < n := by omega
  exact ⟨(S.inverse_iff hp hB).mpr (S.sharp hn hB).1,
    fun _ h => (S.sharp hn hB).2 ((S.inverse_iff hp hB).mp h)⟩

end
end PhyLean.InversePositive
