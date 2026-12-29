import Mathlib.LinearAlgebra.Matrix.PosDef
import PhyLean.SharpPath

/-! Inverse-positive real SPD matrices. Zeros in the inverse are allowed. -/
open Finset Matrix
namespace PhyLean

structure InversePositive (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  pd : A.PosDef
  inv_nonneg : ∀ i j, 0 ≤ A⁻¹ i j

namespace InversePositive
noncomputable section
variable {n : ℕ} (S : InversePositive n) {w u : Fin n → ℝ} {g : ℝ}

def p := S.A⁻¹ *ᵥ (fun _ => (1:ℝ))
def mass := ∑ i, S.p i

theorem sym (i j : Fin n) : S.A i j = S.A j i := by
  simpa using S.pd.1.apply j i

theorem row (i : Fin n) : ∑ j, S.A i j * S.p j = 1 := by
  change (S.A *ᵥ S.p) i = 1
  rw [p, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp S.pd.isUnit),
    one_mulVec]

theorem pos (i : Fin n) : 0 < S.p i := by
  simp only [p, mulVec, dotProduct, mul_one]
  exact sum_pos' (fun j _ => S.inv_nonneg i j) ⟨i,mem_univ _,S.pd.inv.diag_pos⟩

theorem mass_pos (hn : 0 < n) : 0 < S.mass :=
  sum_pos (fun i _ => S.pos i) ⟨⟨0,hn⟩,mem_univ _⟩

def Lower (w : Fin n → ℝ) (g : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, g * (∑ i, x i ^ 2 / w i) ≤ ∑ i, x i * ∑ j, S.A i j * x j

def gap (w : Fin n → ℝ) := sSup {g | S.Lower w g}

/-- Completing a square against the inverse quadratic form. -/
theorem dual (x y : Fin n → ℝ) :
    2 * (x ⬝ᵥ y) ≤ x ⬝ᵥ (S.A *ᵥ x) + y ⬝ᵥ (S.A⁻¹ *ᵥ y) := by
  have tr : S.Aᵀ = S.A := by ext i j; exact S.sym j i
  have eq : S.A *ᵥ (S.A⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp S.pd.isUnit), one_mulVec]
  have m : (S.A⁻¹ *ᵥ y) ⬝ᵥ (S.A *ᵥ x) = x ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, tr, eq, dotProduct_comm]
  have z := S.pd.posSemidef.dotProduct_mulVec_nonneg (x - S.A⁻¹ *ᵥ y)
  rw [star_trivial, mulVec_sub, eq, sub_dotProduct, dotProduct_sub, dotProduct_sub, m,
    dotProduct_comm (S.A⁻¹ *ᵥ y) y] at z
  linarith only [z]

/-- Weighted row-sum majorizer of the entrywise nonnegative inverse. -/
theorem majorize {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (y : Fin n → ℝ) :
    y ⬝ᵥ (S.A⁻¹ *ᵥ y) ≤ ∑ i, (S.A⁻¹ *ᵥ r) i * (y i ^ 2 / r i) := by
  let H := S.A⁻¹
  let f (i j : Fin n) := H i j * r j * (y i ^ 2 / r i)
  have pair (i j : Fin n) : 2 * (y i * (H i j * y j)) ≤ f i j + f j i := by
    have e : H j i = H i j := by simpa [H] using S.pd.inv.1.apply i j
    unfold f
    rw [e]
    have hi := hr i
    have hj := hr j
    have a : 0 ≤ H i j := S.inv_nonneg i j
    field_simp
    nlinarith only [mul_nonneg a (sq_nonneg (r j * y i - r i * y j))]
  have z := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib, ← Finset.mul_sum] at z
  rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from sum_comm] at z
  unfold f at z
  simp only [← Finset.sum_mul] at z
  unfold H at z
  simp only [mulVec, dotProduct]
  linarith only [z]

theorem certify (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    (h : ∀ i, g * u i ≤ w i * ∑ j, S.A i j * u j) : S.Lower w g := by
  intro x
  by_cases hg : 0 < g
  · let r := S.A *ᵥ u
    have hr (i : Fin n) : 0 < r i :=
      pos_of_mul_pos_right ((mul_pos hg (hu i)).trans_le (h i)) (hw i).le
    have e : S.A⁻¹ *ᵥ r = u := by
      unfold r
      rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp S.pd.isUnit), one_mulVec]
    let y := fun i => x i * r i / u i
    have a := S.majorize hr y
    rw [e] at a
    have b : (∑ i, u i * (y i ^ 2 / r i)) = x ⬝ᵥ y := by
      apply sum_congr rfl
      intro i _
      have hi := hu i
      have hj := hr i
      unfold y
      field_simp
    rw [b] at a
    have c : g * (∑ i, x i ^ 2 / w i) ≤ x ⬝ᵥ y := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i _
      have hi := hu i
      have hj := hw i
      have l : g*u i ≤ w i*r i := h i
      unfold y
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (x i))]
    change _ ≤ x ⬝ᵥ (S.A *ᵥ x)
    linarith only [a,c,S.dual x y]
  · apply le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hg)
      (sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)))
    simpa [dotProduct,mulVec] using S.pd.posSemidef.dotProduct_mulVec_nonneg x

theorem diag_bound (i : Fin n) : 1 ≤ S.A i i * S.p i := by
  have z : S.Lower S.p 1 := S.certify S.pos S.pos (by intro j; rw [S.row]; simp)
  have e := z (fun j => if j = i then 1 else 0)
  simp [ite_pow, ite_div, mul_ite, ite_mul] at e
  exact (div_le_iff₀ (S.pos i)).mp (by simpa using e)

/-- A maximum diagonal controls all entries of its column. -/
theorem column (i : Fin n) (h : ∀ j, S.A j j ≤ S.A i i) (j : Fin n) :
    S.A j i ≤ S.A i i := by
  let v (k : Fin n) : Fin n → ℝ := Pi.single k (1:ℝ)
  have a (k l : Fin n) : v k ⬝ᵥ (S.A *ᵥ v l) = S.A k l := by
    unfold v
    rw [single_dotProduct]
    simp [mulVec, dotProduct_single]
  have z := S.pd.posSemidef.dotProduct_mulVec_nonneg (v i - v j)
  rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    a,a,a,a,S.sym i j] at z
  linarith only [z,h j]

theorem gap_spec (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    0 < S.gap w ∧ IsGreatest {g | S.Lower w g} (S.gap w) := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => w i / S.p i) hne
  have a : S.Lower w (w i / S.p i) := by
    apply S.certify hw S.pos
    intro j
    rw [S.row, mul_one]
    exact (le_div_iff₀ (S.pos j)).mp (hi j (mem_univ _))
  have ne : {g | S.Lower w g}.Nonempty := ⟨_,a⟩
  have b : BddAbove {g | S.Lower w g} := by
    refine ⟨S.mass / (∑ j, S.p j ^ 2 / w j), ?_⟩
    intro g hg
    have z := (show S.Lower w g from hg) S.p
    simp only [S.row, mul_one] at z
    exact (le_div_iff₀ (sum_pos (fun j _ =>
      div_pos (sq_pos_of_pos (S.pos j)) (hw j)) hne)).mpr z
  refine ⟨lt_of_lt_of_le (div_pos (hw i) (S.pos i)) (le_csSup b a), ?_, fun _ h => le_csSup b h⟩
  change S.Lower w _
  intro x
  by_cases e : x = 0
  · simp [e]
  have hx : 0 < ∑ j, x j ^ 2 / w j := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    exact sum_pos' (fun k _ => div_nonneg (sq_nonneg _) (hw k).le)
      ⟨j,mem_univ _,div_pos (sq_pos_of_ne_zero hj) (hw j)⟩
  exact (le_div_iff₀ hx).mp (csSup_le ne fun _ h =>
    (le_div_iff₀ hx).mpr ((show S.Lower w _ from h) x))

end
end InversePositive
end PhyLean
