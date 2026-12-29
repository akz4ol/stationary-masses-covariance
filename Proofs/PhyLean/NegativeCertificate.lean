import PhyLean.NegativeRoots

/-! Rational lower and upper certificates, independent of any search procedure. -/
open Finset Matrix
namespace PhyLean.Reversible
noncomputable section
variable {n r : ℕ} (C : Reversible n)

theorem harmonic_abs {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) :
    (C.mean (fun i => |f i-C.harmonic f|))^2 ≤ C.loss f := by
  rw [loss,C.harmonic_identity hf]
  unfold mean
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => (mul_pos (C.positive i) (hf i)).le
  · exact fun i _ => mul_nonneg (div_pos (C.positive i) (hf i)).le (sq_nonneg _)
  intro i _
  rw [mul_pow,sq_abs]
  have hi := hf i
  apply le_of_eq
  field_simp

def gram (w : Fin r → ℝ) (v : Fin r → Fin n → ℝ) (i j : Fin n) :=
  ∑ a, w a*v a i*v a j

theorem gram_nonneg {w : Fin r → ℝ} (v : Fin r → Fin n → ℝ)
    (hw : ∀ a, 0 ≤ w a) (y : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, gram w v i j * y i * y j := by
  have e : (∑ i, ∑ j, gram w v i j * y i * y j) =
      ∑ a, w a * (∑ i, v a i*y i)^2 := by
    unfold gram
    simp only [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sq,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [e]
  exact sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)

theorem gram_certificate {k : ℝ} (hk : 0 ≤ k) {w : Fin r → ℝ}
    (v : Fin r → Fin n → ℝ) (hw : ∀ a, 0 ≤ w a)
    (box : ∀ i j, |C.P i j-C.π j*(1+gram w v i j)| ≤ k*C.π j) :
    -k ≤ C.negativePart := by
  apply C.program_maximal (by linarith)
  intro f hf
  let x := fun i => f i + -C.harmonic f
  let y := fun i => C.π i*x i
  have h : (∑ i, |y i|)^2 ≤ C.loss f := by
    simpa only [y,x,abs_mul,abs_of_pos (C.positive _),sub_eq_add_neg,mean] using
      C.harmonic_abs hf
  refine (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hk)).trans ?_
  rw [← C.cov_shift f (-C.harmonic f)]
  change _ ≤ C.cov x
  apply le_trans (le_add_of_nonneg_right (gram_nonneg v hw y))
  unfold cov moment
  change _ ≤ _ - (∑ i, y i)^2
  simp only [sq,dotProduct,mulVec,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  let a := C.P i j-C.π j*(1+gram w v i j)
  have l : |a*y i*x j| ≤ k*|y i| *|y j| := by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (box i j)
      (abs_nonneg (y i))) (abs_nonneg (x j))).trans_eq ?_
    rw [show |y j| = C.π j*|x j| by rw [show y j = C.π j*x j from rfl,abs_mul,
      abs_of_pos (C.positive j)]]
    ring
  have p := (abs_le.mp l).1
  unfold a at p
  unfold y at p ⊢
  simp only [H,of_apply]
  linarith only [p]

theorem point_upper (i : Fin n) :
    C.negativePart ≤ C.P i i / C.π i - 1 := by
  let x : Fin n → ℝ := fun j => if j = i then 1 else 0
  have h := C.face_bound x (by intro j; unfold x; split <;> norm_num)
  simp [x,cov,mean,moment,mulVec,dotProduct,H,mul_ite,ite_mul] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (C.positive i))
  have hi := C.positive i
  field_simp
  nlinarith

theorem certified_sharp {k : ℝ} (hk : k < 0) (l : k ≤ C.negativePart)
    (u : C.negativePart ≤ k) : IsGreatest {c | C.Valid c} k := by
  have a : ¬ C.H.PosSemidef := by
    intro h
    exact hk.not_ge ((C.program_maximal le_rfl (C.zero_iff.mpr h)).trans u)
  rw [l.antisymm u]
  exact (C.negative_sharp a).2

/-- A bounded negative rank-one term with a saturated coordinate. -/
theorem mode_sharp {k a : ℝ} (hk : 0 < k) (ha : 0 ≤ a)
    (v s : Fin n → ℝ) (hs : ∀ j, |s j| ≤ 1)
    (form : ∀ i j, C.P i j = C.π j*(1+a*v i*v j-k*s i*s j))
    (i : Fin n) (vi : v i = 0) (si : s i^2 = 1) :
    IsGreatest {c | C.Valid c} (-k) := by
  apply C.certified_sharp (neg_lt_zero.mpr hk)
  · apply C.gram_certificate hk.le (w := fun _ : Fin 1 => a) (fun _ => v) (fun _ => ha)
    intro j l
    rw [form,gram,Fin.sum_univ_one]
    rw [show C.π l*(1+a*v j*v l-k*s j*s l)-C.π l*(1+a*v j*v l) =
      -(k*C.π l*s j*s l) by ring,abs_neg,abs_mul,abs_mul,
      abs_of_pos (mul_pos hk (C.positive l))]
    exact (mul_le_of_le_one_right (by have := C.positive l; positivity) (hs l)).trans
      (mul_le_of_le_one_right (mul_pos hk (C.positive l)).le (hs j))
  refine (C.point_upper i).trans_eq ?_
  rw [form,vi,show 1+a*0*0-k*s i*s i = 1-k by linear_combination -k*si,
    mul_div_cancel_left₀ _ (C.positive i).ne']
  ring

end
end PhyLean.Reversible
