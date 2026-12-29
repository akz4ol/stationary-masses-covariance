import PhyLean.Covariance

/-! Classification of the nonnegative coefficients, including singular chains. -/
open Matrix Finset
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n) {c : ℝ}

include C in
theorem positive_shift (x : Fin n → ℝ) : ∃ a : ℝ, ∀ i, 0 < x i + a := by
  obtain ⟨k,_,h⟩ := exists_min_image univ x ⟨⟨0,C.size⟩,mem_univ _⟩
  exact ⟨1-x k,fun i => by linarith [h i (mem_univ _)]⟩

theorem zero_iff : C.Valid 0 ↔ C.H.PosSemidef := by
  constructor
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg C.hermitian
    intro x
    obtain ⟨a,ha⟩ := C.positive_shift x
    have z := h _ ha
    rw [zero_mul,C.cov_shift,cov] at z
    rw [star_trivial]
    exact (sq_nonneg _).trans (sub_nonneg.mp z)
  · intro h f _
    rw [zero_mul,← C.centered_moment]
    simpa only [moment,star_trivial] using h.dotProduct_mulVec_nonneg (fun i => f i-C.mean f)

theorem pd_of_valid (hc : 0 < c) (valid : C.Valid c) : C.H.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos C.hermitian
  intro x hx
  rw [star_trivial]
  change 0 < C.moment x
  obtain ⟨a,ha⟩ := C.positive_shift x
  have h := valid _ ha
  rw [C.cov_shift,cov] at h
  have l := C.loss_nonneg ha
  by_contra! e
  have m : C.mean x = 0 := by nlinarith [mul_nonneg hc.le l]
  have t : C.loss (fun i => x i+a) = 0 := by
    exact le_antisymm (nonpos_of_mul_nonpos_right (by rw [m] at h; linarith) hc) l
  let b := C.harmonic (fun i => x i+a)
  have eq (i : Fin n) : x i = b-a := by
    linarith [show x i+a=b from C.constant_of_loss ha t i]
  have z : C.mean x = b-a := by
    unfold mean
    simp_rw [eq]
    rw [← Finset.sum_mul,C.total,one_mul]
  exact hx (funext fun i => (eq i).trans (z.symm.trans m))

theorem positive_iff (hn : 2 ≤ n) : (∃ c, 0 < c ∧ C.Valid c) ↔ C.H.PosDef := by
  constructor
  · rintro ⟨_,h,v⟩
    exact C.pd_of_valid h v
  · intro pd
    exact ⟨C.coeff,one_div_pos.mpr (sub_pos.mpr (C.d_gt_one pd hn)),(C.sharp pd hn).1⟩

theorem singular_sharp (ps : C.H.PosSemidef) (notPD : ¬ C.H.PosDef) :
    IsGreatest {c | C.Valid c} 0 := by
  exact ⟨C.zero_iff.mpr ps, fun _ h => le_of_not_gt fun hc => notPD (C.pd_of_valid hc h)⟩

theorem no_nonnegative (h : ¬ C.H.PosSemidef) (hc : 0 ≤ c) : ¬ C.Valid c := by
  intro v
  apply h
  apply C.zero_iff.mp
  intro f hf
  rw [zero_mul]
  exact (mul_nonneg hc (C.loss_nonneg hf)).trans (v f hf)

end
end PhyLean.Reversible
