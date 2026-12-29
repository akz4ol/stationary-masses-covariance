import PhyLean.Robustness

/-! Closed solution of the Dirichlet problem A p = 1 for the q-singlet. -/
namespace PhyLean.Deformed
noncomputable section

def ofRatio (q : ℝ) (hq : 0 < q) : Shape where
  a := 1 / √(1+q^2)
  b := q / √(1+q^2)
  ha := by positivity
  hb := by positivity
  unit := by
    have h : 0 < √(1+q^2) := by positivity
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp

theorem ofRatio_c {q : ℝ} (hq : 0 < q) : c (ofRatio q hq) = q/(1+q^2) := by
  change 1 / √(1+q^2) * (q / √(1+q^2)) = _
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity), one_mul]

variable (d : Shape) {n : ℕ}

def ratio := d.b / d.a
theorem ratio_pos : 0 < ratio d := div_pos d.hb d.ha
theorem ratio_eq : c d * (1 + ratio d ^ 2) = ratio d := by
  have ha := d.ha
  unfold ratio c
  field_simp
  linear_combination d.b * d.unit

private theorem strict (h : ratio d ≠ 1) : 0 < 1-2*c d := by
  have hne : d.a ≠ d.b := fun he => h (by unfold ratio; rw [← he, div_self d.ha.ne'])
  unfold c
  nlinarith [d.unit, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

def geom (n k : ℕ) :=
  ((1-(ratio d)^k)*(1-(ratio d)^(n+1-k))) / ((1-2*c d)*(1+(ratio d)^(n+1)))

def profile (n : ℕ) : Fin n → ℝ :=
  if ratio d = 1 then Chain.profile n else Chain.interior n (geom d n)

theorem profile_pos (i : Fin n) : 0 < profile d n i := by
  unfold profile
  split
  · exact Chain.profile_pos i
  rename_i h
  have hq := ratio_pos d
  have hd := strict d h
  have hk : n+1-(i.val+1) ≠ 0 := by omega
  unfold Chain.interior geom
  apply div_pos _ (by positivity)
  rcases lt_or_gt_of_ne h with hl|hr
  · exact mul_pos (sub_pos.mpr (pow_lt_one₀ hq.le hl (Nat.succ_ne_zero _)))
      (sub_pos.mpr (pow_lt_one₀ hq.le hl hk))
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (one_lt_pow₀ hr (Nat.succ_ne_zero _)))
      (sub_neg.mpr (one_lt_pow₀ hr hk))

private theorem geom_expand (k : ℕ) (hk : k ≤ n+1) :
    geom d n k = (1+ratio d^(n+1)-ratio d^k-ratio d^(n+1-k)) /
      ((1-2*c d)*(1+ratio d^(n+1))) := by
  unfold geom
  congr 1
  have he : ratio d^k * ratio d^(n+1-k) = ratio d^(n+1) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  linarith only [he]

theorem profile_row (i : Fin n) : row d (profile d n) i = 1 := by
  unfold profile
  split
  · rename_i h
    rw [affine, Chain.profile_row]
    have hc := ratio_eq d
    rw [h] at hc
    have : 2*c d = 1 := by linarith
    rw [this]; ring
  rename_i h
  rw [stencil d _ (by simp [geom]) (by simp [geom]),
    geom_expand d _ (by omega), geom_expand d _ (by omega), geom_expand d _ (by omega)]
  let k := n+1-(i.val+2)
  have e1 : n+1-(i.val+1) = k+1 := by unfold k; omega
  have e2 : n+1-i.val = k+2 := by unfold k; omega
  rw [e1, e2]
  rw [show n+1-(i.val+2) = k from rfl]
  have hp := strict d h
  have hq := ratio_pos d
  have hd : 0 < (1-2*c d)*(1+ratio d^(n+1)) := by positivity
  rw [← add_div, ← mul_div_assoc, ← sub_div, div_eq_iff hd.ne']
  simp only [pow_succ]
  linear_combination (ratio d ^ i.val + ratio d ^ k) * ratio_eq d

end
end PhyLean.Deformed
