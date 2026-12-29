import PhyLean.Profile

/-! A scalar shooting argument yields a sharp positive certificate for
every finite, positively weighted open chain. -/
namespace PhyLean.Chain
noncomputable section
variable {n : ℕ}

def coeff (w : Fin n → ℝ) (k : ℕ) := if h : k < n then w ⟨k,h⟩ else 1

namespace Jacobi

/-- Initial values at the left ghost point and the first bond. -/
def shoot (s : ℝ) (w : Fin n → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k+2 => s * (1 - t / coeff w k) * shoot s w t (k+1) - shoot s w t k

theorem zero_pos {s : ℝ} (hs : 2 ≤ s) (w : Fin n → ℝ) (k : ℕ) :
    0 < shoot s w 0 (k+1) := by
  suffices 0 ≤ shoot s w 0 k ∧ shoot s w 0 k < shoot s w 0 (k+1) from
    this.1.trans_lt this.2
  induction k with
  | zero => simp [shoot]
  | succ k ih =>
    refine ⟨ih.1.trans ih.2.le, ?_⟩
    rw [shoot.eq_3, zero_div, sub_zero, mul_one]
    nlinarith [ih.1, ih.2]

theorem shoot_cont (s : ℝ) (w : Fin n → ℝ) (k : ℕ) : Continuous fun t => shoot s w t k := by
  induction k using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more k a b =>
    simp only [shoot]
    exact (continuous_const.mul ((continuous_const.sub (continuous_id.div_const _)))).mul b
      |>.sub a

/-- A zero cannot occur inside a nonnegative solution starting at one. -/
theorem strict_interior {s : ℝ} {w : Fin n → ℝ} {t : ℝ}
    (h : ∀ k ≤ n, 0 ≤ shoot s w t (k+1)) (i : ℕ) (hi : i < n) :
    0 < shoot s w t (i+1) := by
  induction i with
  | zero => simp [shoot]
  | succ k ih =>
    apply lt_of_le_of_ne (h _ hi.le)
    intro he
    have hn := h (k+1+1) hi
    rw [shoot, ← he, mul_zero] at hn
    linarith [ih (by omega)]

/-- Maximize the trial energy while all amplitudes through the right
ghost point stay nonnegative. At the maximum the ghost amplitude vanishes. -/
theorem shooting_root {s : ℝ} (hs : 2 ≤ s) (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ g : ℝ, 0 < g ∧ shoot s w g (n+1) = 0 ∧ ∀ k < n, 0 < shoot s w g (k+1) := by
  let b := coeff w 0
  have hb : 0 < b := by simp [b, coeff, hn, hw]
  let K := Set.Icc 0 b ∩ ⋂ i : Fin (n+1), {t | 0 ≤ shoot s w t (i.val+1)}
  have compact : IsCompact K := isCompact_Icc.inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (shoot_cont s w (i.val+1)))
  have nonempty : K.Nonempty := by
    refine ⟨0, ⟨le_rfl, hb.le⟩, Set.mem_iInter.mpr fun i => ?_⟩
    change 0 ≤ shoot s w 0 (i.val+1)
    exact (zero_pos hs w i.val).le
  obtain ⟨g, hg, maxg⟩ := compact.exists_isMaxOn nonempty continuous_id.continuousOn
  have nonneg (k : ℕ) (hk : k ≤ n) : 0 ≤ shoot s w g (k+1) :=
    Set.mem_iInter.mp hg.2 ⟨k,by omega⟩
  have pos := strict_interior nonneg
  have last : shoot s w g (n+1) = 0 := by
    by_contra ne
    have allpos (k : ℕ) (hk : k ≤ n) : 0 < shoot s w g (k+1) := by
      rcases hk.eq_or_lt with rfl|hlt
      · exact (nonneg _ le_rfl).lt_of_ne (Ne.symm ne)
      · exact pos k hlt
    have lt : g < b := by
      have h2 := allpos 1 hn
      change 0 < s * (1 - g / b) * 1 - 0 at h2
      exact (div_lt_one hb).mp (by nlinarith)
    let U := Set.Iio b ∩ ⋂ i : Fin (n+1), {t | 0 < shoot s w t (i.val+1)}
    have op : IsOpen U := isOpen_Iio.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (shoot_cont s w (i.val+1)))
    have mem : g ∈ U := ⟨lt, Set.mem_iInter.mpr fun i => allpos i.val (by omega)⟩
    obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.mp op g mem
    have next : g + ε/2 ∈ U := by
      apply sub
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have feasible : g + ε/2 ∈ K := by
      refine ⟨⟨by linarith [hg.1.1], next.1.le⟩, Set.mem_iInter.mpr fun i => ?_⟩
      change 0 ≤ shoot s w (g+ε/2) (i.val+1)
      exact le_of_lt (show 0 < shoot s w (g+ε/2) (i.val+1) from Set.mem_iInter.mp next.2 i)
    have hm : g + ε/2 ≤ g := maxg feasible
    linarith
  refine ⟨g, hg.1.1.lt_of_ne ?_, last, pos⟩
  intro h
  rw [← h] at last
  exact (zero_pos hs w n).ne' last

end Jacobi

abbrev shoot (w : Fin n → ℝ) (t : ℝ) := Jacobi.shoot 2 w t

theorem shoot_zero (w : Fin n → ℝ) (k : ℕ) : shoot w 0 k = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [shoot, Jacobi.shoot]
  | one => simp [shoot, Jacobi.shoot]
  | more k a b => unfold shoot at *; rw [Jacobi.shoot.eq_3 2 w 0 k, a, b]; push_cast; ring

theorem shoot_cont (w : Fin n → ℝ) (k : ℕ) : Continuous fun t => shoot w t k :=
  Jacobi.shoot_cont 2 w k

theorem strict_interior {w : Fin n → ℝ} {t : ℝ}
    (h : ∀ k ≤ n, 0 ≤ shoot w t (k+1)) (i : ℕ) (hi : i < n) :
    0 < shoot w t (i+1) := Jacobi.strict_interior h i hi

theorem shooting_root (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ g : ℝ, 0 < g ∧ shoot w g (n+1) = 0 ∧ ∀ k < n, 0 < shoot w g (k+1) :=
  Jacobi.shooting_root (s := 2) le_rfl hn w hw

theorem shoot_rows (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {g : ℝ}
    (last : shoot w g (n+1) = 0) (i : Fin n) :
    g * interior n (shoot w g) i = w i * row (interior n (shoot w g)) i := by
  rw [stencil _ (by rfl) last]
  unfold shoot
  rw [Jacobi.shoot.eq_3 2 w g i.val]
  have e : coeff w i.val = w i := by simp [coeff, i.isLt]
  rw [e]
  unfold interior
  have h := (hw i).ne'
  field_simp
  ring

theorem sharp (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ g, Exact w g ∧ shoot w g (n+1) = 0 ∧ ∀ k < n, 0 < shoot w g (k+1) := by
  obtain ⟨g,hg,last,pos⟩ := shooting_root hn w hw
  exact ⟨g, exact_of_rows hn hw (u := interior n (shoot w g))
    (fun i => pos i.val i.isLt) hg (shoot_rows w hw last), last, pos⟩

/-- Every positive root produces a nonzero eigenvector. Consequently the
first positive root is the many-body gap, even for unequal couplings. -/
theorem first_root (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ g, Exact w g ∧ IsLeast {t : ℝ | 0 < t ∧ shoot w t (n+1) = 0} g := by
  obtain ⟨g, ex, last, _⟩ := sharp hn w hw
  refine ⟨g, ex, ⟨ex.positive, last⟩, ?_⟩
  intro t ht
  obtain ⟨ht, hz⟩ := ht
  have eq := shoot_rows w hw hz
  apply ex.lower _ _ _ ht (mode_eigen eq)
  intro h
  let i : Fin n := ⟨0, hn⟩
  have hr : row (interior n (shoot w t)) i ≠ 0 := by
    intro he
    have e := eq i
    rw [he, mul_zero] at e
    change t * 1 = 0 at e
    exact ht.ne' (by simpa using e)
  have he := projected_mode (interior n (shoot w t)) i
  rw [h, map_zero] at he
  exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (edge_ne i)) he.symm

/-- A second positive trial vector gives an upper bound by reversing all
row inequalities. The two witnesses may differ. -/
theorem bracket (hn : 0 < n) {w u v : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) {lo hi : ℝ}
    (lower : ∀ i, lo * u i ≤ w i * row u i)
    (upper : ∀ i, w i * row v i ≤ hi * v i) :
    ∃ g, Exact w g ∧ lo ≤ g ∧ g ≤ hi := by
  obtain ⟨g, hg, last, pos⟩ := shooting_root hn w hw
  let z := interior n (shoot w g)
  have hz (i : Fin n) : 0 < z i := pos _ i.isLt
  have eq : ∀ i, g * z i = w i * row z i := shoot_rows w hw last
  have ex := exact_of_rows hn hw hz hg eq
  obtain ⟨x,hx,he⟩ := ex.attained
  refine ⟨g, ex, certified hw hu lower x g hx hg he, ?_⟩
  obtain ⟨i, _, maxv⟩ := Finset.exists_max_image Finset.univ (fun j => v j / z j)
    ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  have cmp : v i * row z i ≤ z i * row v i := by
    unfold row
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : i = j
    · subst j; exact le_of_eq (by ring)
    have le := (div_le_div_iff₀ (hz j) (hz i)).mp (maxv j hj)
    have h' := mul_le_mul_of_nonpos_left le (off i j h)
    linarith only [h']
  apply le_of_mul_le_mul_right _ (mul_pos (hz i) (hv i))
  calc
    _ = w i * (v i * row z i) := by rw [← mul_assoc, eq i]; ring
    _ ≤ w i * (z i * row v i) := mul_le_mul_of_nonneg_left cmp (hw i).le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (upper i) (hz i).le]

end
end PhyLean.Chain
