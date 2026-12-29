import PhyLean.Chain

/-! Dirichlet profiles for weighted open chains. Site count is n+1. -/
open Finset
namespace PhyLean.Chain
noncomputable section
variable {n : ℕ}

/-- Read a profile at interior grid points 1,...,n. -/
def interior (n : ℕ) (f : ℕ → ℝ) (i : Fin n) := f (i.val + 1)

/-- The scalar comparison matrix acts by half the discrete Dirichlet Laplacian. -/
theorem stencil (f : ℕ → ℝ) (h0 : f 0 = 0) (hn : f (n+1) = 0) (i : Fin n) :
    row (interior n f) i = f (i.val+1) - (f i.val + f (i.val+2)) / 2 := by
  have at_j (j : Fin n) : A i j * interior n f j =
      (if i = j then f (i.val+1) else 0) -
      ((if j.val+1 = i.val then f i.val else 0) +
       (if j.val = i.val+1 then f (i.val+2) else 0)) / 2 := by
    unfold A interior
    by_cases eq : i = j
    · subst j; simp
    by_cases l : j.val+1 = i.val
    · rw [if_neg eq, if_pos (Or.inr l), if_neg eq, if_pos l, if_neg (by omega), l]
      ring
    by_cases r : j.val = i.val+1
    · rw [if_neg eq, if_pos (Or.inl r.symm), if_neg eq, if_neg l, if_pos r, r]
      ring
    rw [if_neg eq, if_neg (by omega), if_neg eq, if_neg l, if_neg r]
    ring
  have left : (∑ j : Fin n, if j.val+1 = i.val then f i.val else 0) = f i.val := by
    by_cases h : i.val = 0
    · simp [h, h0]
    let k : Fin n := ⟨i.val-1, by omega⟩
    have hk : k.val+1 = i.val := by dsimp [k]; omega
    rw [sum_eq_single k, if_pos hk]
    · intro j _ hj
      exact if_neg (by omega)
    · simp
  have right : (∑ j : Fin n, if j.val = i.val+1 then f (i.val+2) else 0) =
      f (i.val+2) := by
    by_cases h : i.val+1 < n
    · let k : Fin n := ⟨i.val+1,h⟩
      have hk : k.val = i.val+1 := rfl
      rw [sum_eq_single k, if_pos hk]
      · intro j _ hj
        exact if_neg (by omega)
      · simp
    · simp [show i.val+2 = n+1 by omega, hn]
  unfold row
  simp_rw [at_j]
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib, left, right]
  simp

def parabola (n k : ℕ) : ℝ := (k : ℝ) * (n + 1 - (k : ℝ))
def profile (n : ℕ) := interior n (parabola n)

theorem profile_pos (i : Fin n) : 0 < profile n i := by
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  unfold profile interior parabola
  push_cast
  exact mul_pos (by positivity) (by linarith)

theorem profile_row (i : Fin n) : row (profile n) i = 1 := by
  unfold profile
  rw [stencil _ (by simp [parabola]) (by simp [parabola])]
  unfold parabola
  push_cast
  ring

/-- Works for every positive weight vector, using any common lower bound
on wᵢ / ((i+1)(n-i)). -/
theorem parabolic_bound {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {g : ℝ}
    (h : ∀ i, g * profile n i ≤ w i) : Gap.PositiveGap (H w) g :=
  certified hw profile_pos fun i => by rw [profile_row, mul_one]; exact h i

theorem exact_parabolic (hn : 0 < n) {g : ℝ} (hg : 0 < g) :
    Exact (fun i => g * profile n i) g :=
  exact_of_rows hn (fun i => mul_pos hg (profile_pos i)) profile_pos hg
    fun i => by rw [profile_row, mul_one]

end
end PhyLean.Chain
