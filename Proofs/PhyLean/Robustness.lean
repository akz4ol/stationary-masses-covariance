import PhyLean.DeformedChain
import PhyLean.Shooting

/-! Exact positive certificates and perturbation bounds for deformed singlets. -/
open Finset
namespace PhyLean.Deformed
noncomputable section
variable {n : ℕ} (d : Shape)

def trial (w : Fin n → ℝ) := Chain.Jacobi.shoot (c d)⁻¹ w

theorem trial_rows (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {g : ℝ}
    (last : trial d w g (n+1) = 0) (i : Fin n) :
    g * Chain.interior n (trial d w g) i = w i * row d (Chain.interior n (trial d w g)) i := by
  rw [stencil d _ (by rfl) last]
  unfold trial
  rw [Chain.Jacobi.shoot.eq_3 (c d)⁻¹ w g i.val]
  have e : Chain.coeff w i.val = w i := by simp [Chain.coeff, i.isLt]
  rw [e]
  unfold Chain.interior
  have h := (hw i).ne'
  have hc := (c_pos d).ne'
  field_simp
  ring

theorem sharp (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ g u, Exact d w g ∧ (∀ i, 0 < u i) ∧ ∀ i, g * u i = w i * row d u i := by
  have h : 2 ≤ (c d)⁻¹ := by
    rw [← one_div, le_div_iff₀ (c_pos d)]
    linarith [c_le d]
  obtain ⟨g,hg,last,pos⟩ := Chain.Jacobi.shooting_root h hn w hw
  let u := Chain.interior n (trial d w g)
  have hu : ∀ i, 0 < u i := fun i => pos i.val i.isLt
  have eq := trial_rows d w hw last
  exact ⟨g,u,exact_of_rows d hn hw hu hg eq,hu,eq⟩

variable {d} {w v : Fin n → ℝ} {g t : ℝ}

theorem Exact.unique (a : Exact d w g) (b : Exact d w t) : g = t := by
  obtain ⟨x,hx,he⟩ := a.attained
  obtain ⟨y,hy,hf⟩ := b.attained
  exact le_antisymm (a.lower y t hy b.positive hf) (b.lower x g hx a.positive he)

theorem Exact.witness (ex : Exact d w g) (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    ∃ u, (∀ i, 0 < u i) ∧ ∀ i, g * u i = w i * row d u i := by
  obtain ⟨r,u,er,hu,eq⟩ := sharp d hn w hw
  rw [ex.unique er]
  exact ⟨u,hu,eq⟩

/-- Comparison under arbitrary positive sitewise changes of coupling strength. -/
theorem compare (hn : 0 < n) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (a : Exact d w g) (b : Exact d v t) {r : ℝ} (h : ∀ i, r * w i ≤ v i) : r * g ≤ t := by
  obtain ⟨u,hu,eq⟩ := a.witness hn hw
  obtain ⟨x,hx,he⟩ := b.attained
  refine certified d hv hu (g := r*g) ?_ x t hx b.positive he
  intro i
  have hp : 0 < row d u i := pos_of_mul_pos_right
    (show 0 < w i * row d u i by rw [← eq]; exact mul_pos a.positive (hu i)) (hw i).le
  rw [mul_assoc, eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) hp.le

theorem robust (hn : 0 < n) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (a : Exact d w g) (b : Exact d v t) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, |v i - w i| ≤ ε * w i) : |t - g| ≤ ε * g := by
  have lo := compare hn hw hv a b (r := 1-ε)
    (fun i => by linarith [(abs_le.mp (h i)).1])
  have hp : 0 < 1 + ε := by linarith
  have hi := compare hn hv hw b a (r := 1/(1+ε))
    (fun i => by rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith [(abs_le.mp (h i)).2])
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hi
  rw [abs_le]
  constructor <;> linarith

/-- Any real test profile gives an upper estimate for the physical gap. -/
theorem rayleigh (hn : 0 < n) (hw : ∀ i, 0 < w i) (ex : Exact d w g) (v : Fin n → ℝ) :
    g * (∑ i, v i ^ 2 / w i) ≤ ∑ i, v i * row d v i := by
  obtain ⟨z,hz,eq⟩ := ex.witness hn hw
  let y (i : Fin n) := v i / z i
  have hy (i : Fin n) : z i * y i = v i := mul_div_cancel₀ _ (hz i).ne'
  have h := Weighted.comparison (A d) (sym d) (off d) z y hz
  simp_rw [hy] at h
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · apply sum_congr rfl
    intro i _
    change g * (v i ^ 2 / w i) = row d z i * z i * y i ^ 2
    have hwi := (hw i).ne'
    have hzi := (hz i).ne'
    unfold y
    field_simp
    linear_combination v i ^ 2 * eq i
  · apply sum_congr rfl
    intro i _
    rw [row, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    ring

end
end PhyLean.Deformed
