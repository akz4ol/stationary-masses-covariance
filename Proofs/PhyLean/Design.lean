import PhyLean.ShapeProfile

/-! Optimal positive budgets and a local residual correction to the loss bound. -/
open Finset
namespace PhyLean.Deformed
noncomputable section

variable {n : ℕ} {d : Shape} {w : Fin n → ℝ} {g : ℝ}

def mass (d : Shape) (n : ℕ) := ∑ i, profile d n i
def deviation (d : Shape) (w : Fin n → ℝ) (D : ℝ) :=
  ∑ i, (w i - D * profile d n i)^2 / w i

theorem mass_pos (d : Shape) (hn : 0 < n) : 0 < mass d n :=
  sum_pos (fun i _ => profile_pos d i) ⟨⟨0,hn⟩, mem_univ _⟩

theorem design_exact (d : Shape) (hn : 0 < n) {D : ℝ} (hD : 0 < D) :
    Exact d (fun i => D * profile d n i) D :=
  exact_of_rows d hn (fun i => mul_pos hD (profile_pos d i)) (profile_pos d) hD
    fun i => by rw [profile_row, mul_one]

theorem expanded (hw : ∀ i, 0 < w i) {B D : ℝ}
    (total : ∑ i, w i = B) (scale : D * mass d n = B) :
    B + deviation d w D = D^2 * ∑ i, profile d n i ^ 2 / w i := by
  have expansion (i : Fin n) : (w i - D * profile d n i)^2 / w i =
      w i - 2*D * profile d n i + D^2 * (profile d n i ^ 2 / w i) := by
    have hwi := (hw i).ne'
    field_simp
    ring
  unfold mass at scale
  unfold deviation
  simp_rw [expansion]
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    total, mul_assoc 2 D, scale]
  ring

theorem loss (hn : 0 < n) (hw : ∀ i, 0 < w i) (ex : Exact d w g)
    {B D : ℝ} (total : ∑ i, w i = B) (scale : D * mass d n = B) :
    g * (B + deviation d w D) ≤ D * B := by
  have h := rayleigh hn hw ex (profile d n)
  simp only [profile_row, mul_one] at h
  rw [expanded hw total scale, mul_left_comm, ← scale, ← mul_assoc D D, ← sq]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem optimal_design (d : Shape) (hn : 0 < n) {B : ℝ} (hB : 0 < B) :
    let D := B / mass d n
    let design := fun i => D * profile d n i
    (∀ i, 0 < design i) ∧ (∑ i, design i) = B ∧ Exact d design D ∧
    ∀ (v : Fin n → ℝ) (t : ℝ), (∀ i, 0 < v i) → (∑ i, v i) = B →
      Exact d v t → t ≤ D ∧ (t = D ↔ v = design) := by
  intro D design
  have hm := mass_pos d hn
  have hp : 0 < D := div_pos hB hm
  have scale : D * mass d n = B := div_mul_cancel₀ _ hm.ne'
  have opt := design_exact d hn hp
  refine ⟨fun i => mul_pos hp (profile_pos d i), ?_, opt, ?_⟩
  · unfold design
    rw [← Finset.mul_sum]
    exact scale
  intro v t hv total ex
  have h := loss hn hv ex total scale
  have nonneg (i : Fin n) := div_nonneg (sq_nonneg (v i - D * profile d n i)) (hv i).le
  have hd : 0 ≤ deviation d v D := sum_nonneg fun i _ => nonneg i
  refine ⟨le_of_mul_le_mul_right (by linarith [mul_nonneg ex.positive.le hd] : t*B ≤ D*B) hB, ?_, ?_⟩
  · intro ht
    rw [ht] at h
    funext i
    have le : (v i - D * profile d n i)^2 / v i ≤ deviation d v D :=
      single_le_sum (fun j _ => nonneg j) (mem_univ i)
    by_contra ne
    have hpos := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (hv i)
    linarith [mul_pos hp (lt_of_lt_of_le hpos le)]
  · intro he
    subst v
    exact ex.unique opt

/-- Rayleigh test with a single-coordinate correction. -/
theorem local_test (hn : 0 < n) (hw : ∀ i, 0 < w i) (ex : Exact d w g)
    (i : Fin n) (r : ℝ) :
    g * (∑ j, profile d n j ^ 2 / w j) +
      2*r*(1-g*profile d n i/w i) - (1-g/w i)*r^2 ≤ mass d n := by
  let p := profile d n
  let v (j : Fin n) := p j - if j = i then r else 0
  have act (j : Fin n) : row d v j = 1 - A d j i * r := by
    unfold row v
    simp_rw [mul_sub, mul_ite, mul_zero]
    rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _)]
    rw [← row, show row d p j = 1 from profile_row d j]
  have lhs (j : Fin n) : v j ^ 2 / w j = p j ^ 2 / w j +
      (if j = i then (r^2-2*r*p i)/w i else 0) := by
    unfold v
    split
    · subst j; ring
    · ring
  have rhs (j : Fin n) : v j * row d v j = p j - r * (A d i j * p j) +
      (if j = i then r^2-r else 0) := by
    rw [act, sym d j i]
    unfold v
    split
    · subst j; simp [A]; ring
    · ring
  have h := rayleigh hn hw ex v
  simp_rw [lhs, rhs] at h
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_add_distrib,
    sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq', if_pos (mem_univ _)] at h
  have hp : (∑ j, A d i j * p j) = 1 := profile_row d i
  rw [hp] at h
  change g * (∑ j, p j ^ 2 / w j) + 2*r*(1-g*p i/w i) - (1-g/w i)*r^2 ≤ ∑ j, p j
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Strictly improves the uncorrected estimate at any nonzero residual. -/
theorem corrected_loss (hn : 0 < n) (hw : ∀ i, 0 < w i) (ex : Exact d w g)
    {B D : ℝ} (total : ∑ i, w i = B) (scale : D * mass d n = B) (i : Fin n) :
    g * (B + deviation d w D) +
      D^2 * (1 + g/w i) * (1 - g * profile d n i / w i)^2 ≤ D * B := by
  have h := local_test hn hw ex i (1 - g * profile d n i / w i)
  rw [expanded hw total scale, ← scale]
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg D)
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

end
end PhyLean.Deformed
