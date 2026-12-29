import PhyLean.InverseSpectrum

/-! A single explicit Rayleigh trial already gives the sharp coefficient. -/
open Matrix Finset
namespace PhyLean.InversePositive
noncomputable section
variable {n : ℕ} (S : InversePositive n) {w : Fin n → ℝ} {B d : ℝ}

def trial (w : Fin n → ℝ) := fun i => S.p i / w i
def T (w : Fin n → ℝ) := ∑ i, S.p i ^ 2 / w i
def R (w : Fin n → ℝ) := S.trial w ⬝ᵥ (S.A⁻¹ *ᵥ S.trial w)

theorem T_pos (hn : 0 < n) (hw : ∀ i, 0 < w i) : 0 < S.T w :=
  sum_pos (fun i _ => div_pos (sq_pos_of_pos (S.pos i)) (hw i)) ⟨⟨0,hn⟩,mem_univ _⟩

theorem centered (i : Fin n) (y : Fin n → ℝ) :
    (S.mass*y i - S.p ⬝ᵥ y)^2 ≤ (S.A i i*S.mass-1)*
      (S.mass*(y ⬝ᵥ (S.A⁻¹ *ᵥ y)) - (S.p ⬝ᵥ y)^2) := by
  let e : Fin n → ℝ := Pi.single i 1
  have h1 : e ⬝ᵥ y = y i := by simp [e]
  have h2 : e ⬝ᵥ (S.A *ᵥ e) = S.A i i := by simp [e]
  have h3 : e ⬝ᵥ (S.A *ᵥ S.p) = 1 := by
    unfold e
    rw [single_dotProduct,one_mul]
    exact S.row i
  have h4 : S.p ⬝ᵥ (S.A *ᵥ e) = 1 := by
    have tr : S.Aᵀ = S.A := by ext k l; exact S.sym l k
    rw [dotProduct_mulVec, ← mulVec_transpose,tr,dotProduct_comm,h3]
  have h5 : S.p ⬝ᵥ (S.A *ᵥ S.p) = S.mass := by
    simp only [dotProduct,mulVec,S.row,mul_one,mass]
  have hm := S.mass_pos (Nat.zero_lt_of_lt i.isLt)
  have q (t : ℝ) : 2*t*(S.mass*y i - S.p ⬝ᵥ y) - (S.A i i*S.mass-1)*t^2 ≤
      S.mass*(y ⬝ᵥ (S.A⁻¹ *ᵥ y)) - (S.p ⬝ᵥ y)^2 := by
    have z := S.dual ((S.mass*t) • e + (S.p ⬝ᵥ y-t) • S.p) (S.mass • y)
    simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,h1,h2,h3,h4,h5] at z
    apply le_of_mul_le_mul_left _ hm
    linarith only [z]
  exact Deformed.Path.scalar (by simpa using q 0) q

theorem trial_bound (hn : 0 < n) (hw : ∀ i, 0 < w i) (total : (∑ i, w i) = B)
    (h : ∀ i, S.A i i ≤ d) :
    d*B*S.T w^2 - S.mass*S.T w ≤ (d*S.mass-1)*B*S.R w := by
  have hm := S.mass_pos hn
  have dot : S.p ⬝ᵥ S.trial w = S.T w := by
    unfold dotProduct trial T
    apply sum_congr rfl
    intro i _
    ring
  have nn : 0 ≤ S.mass * S.R w - S.T w ^ 2 := by
    have z := S.dual (S.T w • S.p) (S.mass • S.trial w)
    have e : S.p ⬝ᵥ (S.A *ᵥ S.p) = S.mass := by
      simp only [dotProduct,mulVec,S.row,mul_one,mass]
    simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,e,dot] at z
    unfold R
    apply nonneg_of_mul_nonneg_right _ hm
    linarith only [z]
  have q (i : Fin n) : S.mass^2*(S.p i^2/w i) - (2*S.mass*S.T w)*S.p i +
      w i * S.T w^2 ≤ w i * ((d*S.mass-1)*(S.mass*S.R w-S.T w^2)) := by
    have a := S.centered i (S.trial w)
    rw [dot] at a
    have hi := hw i
    calc
      _ = w i * (S.mass*S.trial w i - S.T w)^2 := by unfold trial; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub (mul_le_mul_of_nonneg_right (h i) hm.le) le_rfl) nn)) hi.le
  have z := sum_le_sum (s := univ) fun i _ => q i
  rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.sum_mul,← Finset.sum_mul,total] at z
  change S.mass^2*S.T w - 2*S.mass*S.T w*S.mass + B*S.T w^2 ≤ _ at z
  apply le_of_mul_le_mul_left _ hm
  linarith only [z]

/-- The trial quotient R/T cannot exceed the largest generalized eigenvalue. -/
theorem trial_upper (hn : 0 < n) (hw : ∀ i, 0 < w i) : S.gap w*S.R w ≤ S.T w := by
  let y := S.trial w
  let x := S.A⁻¹ *ᵥ y
  let g := S.gap w
  obtain ⟨hg,ex,_⟩ := S.gap_spec hn hw
  have e : S.A *ᵥ x = y := by
    unfold x
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp S.pd.isUnit),one_mulVec]
  have a : g * (∑ i, x i ^ 2 / w i) ≤ x ⬝ᵥ (S.A *ᵥ x) := (show S.Lower w g from ex) x
  rw [e,dotProduct_comm] at a
  have q (i : Fin n) : 2*g*(y i*x i) ≤ g^2*(x i^2/w i) + S.p i^2/w i := by
    have hi := hw i
    unfold y trial
    field_simp
    nlinarith only [sq_nonneg (g*x i - S.p i)]
  have z := sum_le_sum (s := univ) fun i _ => q i
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at z
  change 2*g*(y ⬝ᵥ x) ≤ g^2*_ + S.T w at z
  change g*(y ⬝ᵥ x) ≤ S.T w
  linarith only [z,mul_le_mul_of_nonneg_left a hg.le]

def TrialValid (B K : ℝ) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (∑ i, w i) = B →
    S.T w * (B + K*S.dev w (B/S.mass)) ≤ B/S.mass*B*S.R w

theorem trial_valid (hn : 2 ≤ n) (hB : 0 < B) (h : ∀ i, S.A i i ≤ d) :
    S.TrialValid B (S.best d) := by
  intro w hw total
  have hp : 0 < n := by omega
  let D := B/S.mass
  have hd : 0 < D := div_pos hB (S.mass_pos hp)
  have hs : D*S.mass = B := div_mul_cancel₀ _ (S.mass_pos hp).ne'
  have hm := sub_pos.mpr (S.mass_scale hn h)
  have hb : (d*S.mass-1)*S.best d = d*S.mass := mul_div_cancel₀ _ hm.ne'
  have e : B + S.dev w D = D^2*S.T w := S.expanded hw total hs
  have id : (d*S.mass-1)*(B+S.best d*S.dev w D) = D*(d*B*S.T w-S.mass) := by
    linear_combination d*S.mass*e + S.dev w D*hb + (1+d*D*S.T w)*hs
  have l := mul_le_mul_of_nonneg_left (S.trial_bound hp hw total h) hd.le
  change S.T w*(B+S.best d*S.dev w D) ≤ D*B*S.R w
  apply le_of_mul_le_mul_left _ hm
  rw [mul_left_comm _ (S.T w),id]
  linarith only [l]

theorem trial_sharp (hn : 2 ≤ n) (hB : 0 < B) :
    IsGreatest {K | S.TrialValid B K} (S.best (S.maxDiag (by omega))) := by
  have hp : 0 < n := by omega
  refine ⟨S.trial_valid hn hB (fun i => le_sup' (fun j => S.A j j) (mem_univ i)),?_⟩
  intro K h
  apply (S.sharp hn hB).2
  intro w hw total
  have a := mul_le_mul_of_nonneg_left ((show S.TrialValid B K from h) w hw total)
    (S.gap_spec hp hw).1.le
  have b := mul_le_mul_of_nonneg_left (S.trial_upper hp hw)
    (mul_pos (div_pos hB (S.mass_pos hp)) hB).le
  apply le_of_mul_le_mul_left _ (S.T_pos hp hw)
  linarith only [a,b]

end
end PhyLean.InversePositive
