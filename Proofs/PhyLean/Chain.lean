import PhyLean.Weighted
import PhyLean.Exchange

/-! Open spin-1/2 chains with n bonds and n+1 sites. -/
open scoped InnerProductSpace
open PhyLean.Spin Finset
namespace PhyLean.Chain
noncomputable section
variable {n : ℕ}

abbrev Space (n : ℕ) := State (Fin (n+1))
def P (i : Fin n) := bond i.castSucc i.succ
def H (w : Fin n → ℝ) := Weighted.ham P w

def A (i j : Fin n) : ℝ :=
  if i = j then 1 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1/2) else 0

theorem sym (i j : Fin n) : A i j = A j i := by
  unfold A
  split_ifs <;> first | rfl | omega

theorem off (i j : Fin n) (h : i ≠ j) : A i j ≤ 0 := by
  unfold A
  rw [if_neg h]
  split <;> norm_num

theorem proj (i : Fin n) : Gap.Projection (P i) := projection _ _

theorem adjacent (i j : Fin n) (h : i.val + 1 = j.val) (x : Space n) :
    P i (P j (P i x)) = (((1/2 : ℝ) ^ 2 : ℝ) : ℂ) • P i x := by
  have hi : i.succ.val = i.val + 1 := rfl
  have hi0 : i.castSucc.val = i.val := rfl
  have hj : j.succ.val = j.val + 1 := rfl
  have hj0 : j.castSucc.val = j.val := rfl
  have e : i.succ = j.castSucc := by omega
  unfold P
  rw [← e]
  exact compression (by omega) (by omega) (by omega) x

theorem cross (i j : Fin n) (x : Space n) :
    A i j * ‖P i x‖ * ‖P j x‖ ≤ RCLike.re ⟪P i x, P j x⟫_ℂ := by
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
      exact Gap.cross_of_compression (proj i) (proj j) (by norm_num : (0:ℝ) ≤ 1/2)
        (adjacent i j h) x
    · rw [inner_re_symm, mul_right_comm, neg_mul, neg_mul]
      exact Gap.cross_of_compression (proj j) (proj i) (by norm_num : (0:ℝ) ≤ 1/2)
        (adjacent j i h) x
  · rw [zero_mul, zero_mul]
    exact (proj i).cross_nonneg (proj j)
      (distant (by omega) (by omega) (by omega) (by omega)) x

def row (u : Fin n → ℝ) (i : Fin n) := ∑ j, A i j * u j

theorem certified {w u : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    {g : ℝ} (rows : ∀ i, g * u i ≤ w i * row u i) : Gap.PositiveGap (H w) g :=
  Weighted.gap P proj A sym off cross w u hw hu g rows

theorem positive {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (x : Space n) :
    0 ≤ RCLike.re ⟪x, H w x⟫_ℂ := by
  rw [H, Weighted.energy P proj]
  exact sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)

theorem ground (w : Fin n → ℝ) : ∃ x, x ≠ 0 ∧ H w x = 0 := by
  refine ⟨uniform _, uniform_ne, ?_⟩
  simp [H, Weighted.ham, LinearMap.sum_apply, P, uniform_ground]

def edge (i : Fin n) := readBit i.castSucc - readBit i.succ

theorem edge_action (i j : Fin n) : P i (edge j) = (A i j : ℂ) • edge i := by
  have hi : i.succ.val = i.val + 1 := rfl
  have hi0 : i.castSucc.val = i.val := rfl
  have hj : j.succ.val = j.val + 1 := rfl
  have hj0 : j.castSucc.val = j.val := rfl
  unfold P edge A
  rw [map_sub, read_act, read_act]
  split
  · subst j
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Complex.ofReal_one]
    module
  split
  · rename_i h
    rcases h with h|h
    · rw [show j.castSucc = i.succ by omega, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      norm_num
      module
    · rw [show j.succ = i.castSucc by omega, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      norm_num
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp

def mode (u : Fin n → ℝ) := ∑ j, (u j : ℂ) • edge j

theorem projected_mode (u : Fin n → ℝ) (i : Fin n) :
    P i (mode u) = (row u i : ℂ) • edge i := by
  simp only [mode, row, map_sum, map_smul, edge_action, smul_smul, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_smul]
  apply sum_congr rfl
  intro j _
  rw [mul_comm]

theorem mode_eigen {w u : Fin n → ℝ} {g : ℝ}
    (eq : ∀ i, g * u i = w i * row u i) :
    H w (mode u) = (g : ℂ) • mode u := by
  rw [H, Weighted.ham, LinearMap.sum_apply]
  conv_rhs => rw [mode, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, projected_mode, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, eq i]

theorem edge_ne (i : Fin n) : edge i ≠ 0 := by
  intro h
  let s : Config (Fin (n+1)) := fun k => decide (k = i.castSucc)
  have he := congrArg (fun x : Space n => x s) h
  have hn : i.succ ≠ i.castSucc := by
    intro h'
    have : i.val + 1 = i.val := congrArg Fin.val h'
    omega
  simp [edge, readBit, s, hn] at he

structure Exact (w : Fin n → ℝ) (g : ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ RCLike.re ⟪x, H w x⟫_ℂ
  zero : ∃ x, x ≠ 0 ∧ H w x = 0
  positive : 0 < g
  lower : Gap.PositiveGap (H w) g
  attained : ∃ x, x ≠ 0 ∧ H w x = (g : ℂ) • x

theorem exact_of_rows (hn : 0 < n) {w u : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) {g : ℝ} (hg : 0 < g)
    (eq : ∀ i, g * u i = w i * row u i) : Exact w g := by
  refine ⟨positive hw, ground w, hg, certified hw hu (fun i => (eq i).le),
    mode u, ?_, mode_eigen eq⟩
  intro h
  let i : Fin n := ⟨0, hn⟩
  have hr : row u i ≠ 0 := by
    intro hz
    have := eq i
    rw [hz, mul_zero] at this
    exact (mul_pos hg (hu i)).ne' this
  have he := projected_mode u i
  rw [h, map_zero] at he
  exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (edge_ne i)) he.symm

end
end PhyLean.Chain
