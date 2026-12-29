import PhyLean.Deformation
import PhyLean.Profile

/-! Sharp trial-vector certificates for the weighted q-singlet chain. -/
open scoped InnerProductSpace
open PhyLean.Spin Finset
namespace PhyLean.Deformed
noncomputable section
variable {n : ℕ} (d : Shape)

abbrev Space := Chain.Space
def P (i : Fin n) := bond d i.castSucc i.succ
def H (w : Fin n → ℝ) := Weighted.ham (P d) w

def A (i j : Fin n) : ℝ :=
  if i = j then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -c d else 0

theorem sym (i j : Fin n) : A d i j = A d j i := by
  unfold A
  split_ifs <;> first | rfl | omega

theorem off (i j : Fin n) (h : i ≠ j) : A d i j ≤ 0 := by
  unfold A
  rw [if_neg h]
  split <;> simp [(c_pos d).le]

theorem proj (i : Fin n) : Gap.Projection (P d i) := projection d _ _

theorem adjacent (i j : Fin n) (h : i.val + 1 = j.val) (x : Space n) :
    P d i (P d j (P d i x)) = (((c d : ℝ) ^ 2 : ℝ) : ℂ) • P d i x := by
  have hi : i.succ.val = i.val + 1 := rfl
  have hi0 : i.castSucc.val = i.val := rfl
  have hj : j.succ.val = j.val + 1 := rfl
  have hj0 : j.castSucc.val = j.val := rfl
  have e : i.succ = j.castSucc := by omega
  unfold P
  rw [← e]
  exact compression d (by omega) (by omega) (by omega) x

theorem cross (i j : Fin n) (x : Space n) :
    A d i j * ‖P d i x‖ * ‖P d j x‖ ≤ RCLike.re ⟪P d i x, P d j x⟫_ℂ := by
  have hi : i.succ.val = i.val + 1 := rfl
  have hi0 : i.castSucc.val = i.val := rfl
  have hj : j.succ.val = j.val + 1 := rfl
  have hj0 : j.castSucc.val = j.val := rfl
  unfold A
  split
  · subst j
    rw [inner_self_eq_norm_sq, one_mul, sq]
  split
  · rename_i h
    rcases h with h|h
    · rw [neg_mul, neg_mul]
      exact Gap.cross_of_compression (proj d i) (proj d j) (c_pos d).le
        (adjacent d i j h) x
    · rw [inner_re_symm, mul_right_comm, neg_mul, neg_mul]
      exact Gap.cross_of_compression (proj d j) (proj d i) (c_pos d).le
        (adjacent d j i h) x
  · rw [zero_mul, zero_mul]
    exact (proj d i).cross_nonneg (proj d j)
      (distant d (by omega) (by omega) (by omega) (by omega)) x

def row (u : Fin n → ℝ) (i : Fin n) := ∑ j, A d i j * u j

theorem certified {w u : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    {g : ℝ} (rows : ∀ i, g * u i ≤ w i * row d u i) : Gap.PositiveGap (H d w) g :=
  Weighted.gap (P d) (proj d) (A d) (sym d) (off d) (cross d) w u hw hu g rows

theorem positive {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (x : Space n) :
    0 ≤ RCLike.re ⟪x, H d w x⟫_ℂ := by
  rw [H, Weighted.energy (P d) (proj d)]
  exact sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)

theorem ground (w : Fin n → ℝ) : ∃ x, x ≠ 0 ∧ H d w x = 0 := by
  let r : Config (Fin (n+1)) := fun _ => false
  refine ⟨basis r, ?_, ?_⟩
  · intro e
    have h := congrArg (fun x : Space n => x r) e
    simp [basis] at h
  simp [H, Weighted.ham, LinearMap.sum_apply, P, basis_act, r, ket]

def edge (i : Fin n) := diff d i.castSucc i.succ

theorem edge_action (i j : Fin n) : P d i (edge d j) = (A d i j : ℂ) • edge d i := by
  have hi : i.succ.val = i.val + 1 := rfl
  have hi0 : i.castSucc.val = i.val := rfl
  have hj : j.succ.val = j.val + 1 := rfl
  have hj0 : j.castSucc.val = j.val := rfl
  have hne : i.castSucc ≠ i.succ := by omega
  change bond d i.castSucc i.succ ((d.a : ℂ) • site j.castSucc - (d.b : ℂ) • site j.succ) =
    (A d i j : ℂ) • diff d i.castSucc i.succ
  rw [map_sub, map_smul, map_smul]
  unfold A
  split
  · subst j
    rw [site_left d hne, site_right d hne, Complex.ofReal_one, smul_smul, smul_smul,
      ← sub_smul]
    have unit : (d.a : ℂ) * d.a - d.b * (-(d.b : ℂ)) = 1 := by
      have h : (d.a : ℂ)^2 + (d.b : ℂ)^2 = 1 := by exact_mod_cast d.unit
      linear_combination h
    rw [unit]
  split
  · rename_i h
    rcases h with h|h
    · rw [show j.castSucc = i.succ by omega, site_right d hne,
        site_other d (by omega) (by omega)]
      simp only [smul_zero, sub_zero, smul_smul, c, Complex.ofReal_neg, Complex.ofReal_mul, mul_neg]
    · rw [show j.succ = i.castSucc by omega, site_left d hne,
        site_other d (by omega) (by omega)]
      simp only [smul_zero, zero_sub, smul_smul, c, Complex.ofReal_neg, Complex.ofReal_mul, neg_smul, mul_comm]
  · rw [site_other d (by omega) (by omega), site_other d (by omega) (by omega)]
    simp

def mode (u : Fin n → ℝ) := ∑ j, (u j : ℂ) • edge d j

theorem projected_mode (u : Fin n → ℝ) (i : Fin n) :
    P d i (mode d u) = (row d u i : ℂ) • edge d i := by
  simp only [mode, row, map_sum, map_smul, edge_action, smul_smul, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_smul]
  apply sum_congr rfl
  intro j _
  rw [mul_comm]

theorem mode_eigen {w u : Fin n → ℝ} {g : ℝ}
    (eq : ∀ i, g * u i = w i * row d u i) :
    H d w (mode d u) = (g : ℂ) • mode d u := by
  rw [H, Weighted.ham, LinearMap.sum_apply]
  conv_rhs => rw [mode, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, projected_mode d, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, eq i]

theorem edge_ne (i : Fin n) : edge d i ≠ 0 := by
  apply diff_ne
  intro h
  have : i.val = i.val + 1 := congrArg Fin.val h
  omega

structure Exact (w : Fin n → ℝ) (g : ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ RCLike.re ⟪x, H d w x⟫_ℂ
  zero : ∃ x, x ≠ 0 ∧ H d w x = 0
  positive : 0 < g
  lower : Gap.PositiveGap (H d w) g
  attained : ∃ x, x ≠ 0 ∧ H d w x = (g : ℂ) • x

theorem exact_of_rows (hn : 0 < n) {w u : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) {g : ℝ} (hg : 0 < g)
    (eq : ∀ i, g * u i = w i * row d u i) : Exact d w g := by
  refine ⟨positive d hw, ground d w, hg, certified d hw hu (fun i => (eq i).le),
    mode d u, ?_, mode_eigen d eq⟩
  intro h
  let i : Fin n := ⟨0, hn⟩
  have hr : row d u i ≠ 0 := by
    intro hz
    have := eq i
    rw [hz, mul_zero] at this
    exact (mul_pos hg (hu i)).ne' this
  have he := projected_mode d u i
  rw [h, map_zero] at he
  exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (edge_ne d i)) he.symm

theorem affine (u : Fin n → ℝ) (i : Fin n) :
    row d u i = (1-2*c d)*u i + 2*c d * Chain.row u i := by
  have h (j : Fin n) : A d i j * u j =
      (if i = j then (1-2*c d)*u i else 0) + 2*c d * (Chain.A i j * u j) := by
    unfold A Chain.A
    by_cases h : i = j
    · subst j; simp; ring
    rw [if_neg h, if_neg h, if_neg h]
    split <;> ring
  unfold row Chain.row
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem stencil (f : ℕ → ℝ) (h0 : f 0 = 0) (hn : f (n+1) = 0) (i : Fin n) :
    row d (Chain.interior n f) i = f (i.val+1) - c d * (f i.val + f (i.val+2)) := by
  rw [affine, Chain.stencil f h0 hn]
  unfold Chain.interior
  ring

/-- Length-independent lower bound for all finite open chains. -/
theorem uniform_bound {w : Fin n → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ i, m ≤ w i) :
    Gap.PositiveGap (H d w) (m * (d.a - d.b)^2) := by
  apply certified d (fun i => hm.trans_le (hw i)) (@Chain.profile_pos n)
  intro i
  rw [affine, Chain.profile_row, mul_one]
  have eq : 1-2*c d = (d.a-d.b)^2 := by unfold c; nlinarith [d.unit]
  rw [eq, mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hw i)
    (mul_nonneg (sq_nonneg _) (Chain.profile_pos i).le)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (c_pos d).le)) (hm.trans_le (hw i)).le)

end
end PhyLean.Deformed
