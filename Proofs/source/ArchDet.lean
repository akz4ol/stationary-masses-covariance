import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import JetDet
open Finset Matrix
namespace HeightDet
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

theorem arch (A : Matrix I I ℤ) (X : I → ℤ) (hx : ∀ i j, |A i j| ≤ X i) :
    |A.det| ≤ (Nat.factorial (Fintype.card I) : ℤ) * ∏ i, X i := by
  let abv := AbsoluteValue.abs (S := ℤ)
  change abv A.det ≤ _
  rw [← Matrix.det_transpose,Matrix.det_apply]
  apply (abv.sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm I, ∏ i, X i := by
      apply sum_le_sum
      intro σ _
      rw [abv.map_units_int_smul,abv.map_prod]
      exact prod_le_prod (fun _ _ => abv.nonneg _) (fun i _ => hx i (σ i))
    _ = _ := by simp [Fintype.card_perm]

theorem vanishing (p : ℤ) (m : ℕ) (w : J → ℕ)
    (v : J → I → ℤ) (c : I → J → ℤ) (A : Matrix I I ℤ)
    (approx : ∀ i x, p^m ∣ A i x - ∑ j, (p ^ w j * c i j) * v j x)
    (X : I → ℤ) (hx : ∀ i j, |A i j| ≤ X i)
    (small : (Nat.factorial (Fintype.card I) : ℤ) * (∏ i, X i) <
      p ^ (Fintype.card I * m - ∑ j, (m - w j))) : A.det = 0 := by
  by_contra nz
  have h := truncated p m w v c A approx
  have b : A.det ∣ |A.det| := by rcases abs_choice A.det with e|e <;> simp [e]
  have d := Int.le_of_dvd (abs_pos.mpr nz) (h.trans b)
  exact ((arch A X hx).trans_lt small).not_ge d
end HeightDet
