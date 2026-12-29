import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
open Finset Matrix
namespace HeightDet
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

omit [DecidableEq I] in
theorem loss (m : ℕ) (w : J → ℕ) {f : I → J} (hf : Function.Injective f) :
    Fintype.card I * m - (∑ j, (m - w j)) ≤ ∑ i, w (f i) := by
  classical
  have h : ∑ i, (m - w (f i)) ≤ ∑ j, (m - w j) := by
    rw [← Finset.sum_image (s := univ) (f := fun j => m - w j) hf.injOn]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  apply Nat.sub_le_iff_le_add.mpr
  calc
    _ = ∑ _ : I, m := by simp
    _ ≤ ∑ i, (w (f i) + (m - w (f i))) := sum_le_sum fun i _ => by omega
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add_left h _

theorem weighted (p : ℤ) (m : ℕ) (w : J → ℕ)
    (v : J → I → ℤ) (c : I → J → ℤ) (A : Matrix I I ℤ)
    (row : ∀ i, A i = ∑ j, (p ^ w j * c i j) • v j) :
    p ^ (Fintype.card I * m - ∑ j, (m - w j)) ∣ A.det := by
  classical
  let g (i : I) (j : J) := (p ^ w j * c i j) • v j
  let D := (detRowAlternating : (I → ℤ) [⋀^I]→ₗ[ℤ] ℤ)
  change _ ∣ D.toMultilinearMap (fun i => A i)
  simp_rw [row]
  rw [MultilinearMap.map_sum _ g]
  apply Finset.dvd_sum
  intro f _
  change _ ∣ D (fun i => (p ^ w (f i) * c i (f i)) • v (f i))
  rw [D.map_smul_univ _ (fun i => v (f i)), smul_eq_mul]
  by_cases hf : Function.Injective f
  · rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p (loss m w hf)) _) _
  · obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp hf
    rw [D.map_eq_zero_of_eq _ (congrArg v eq) ne,mul_zero]
    exact dvd_zero _

theorem truncated (p : ℤ) (m : ℕ) (w : J → ℕ)
    (v : J → I → ℤ) (c : I → J → ℤ) (A : Matrix I I ℤ)
    (approx : ∀ i x, p^m ∣ A i x - ∑ j, (p ^ w j * c i j) * v j x) :
    p ^ (Fintype.card I * m - ∑ j, (m - w j)) ∣ A.det := by
  classical
  choose r hr using approx
  let b : J ⊕ I → ℕ := Sum.elim w (fun _ => m)
  let u : J ⊕ I → I → ℤ := Sum.elim v r
  let a (i : I) : J ⊕ I → ℤ := Sum.elim (c i) (fun k => if k = i then 1 else 0)
  have h : ∀ i, A i = ∑ j, (p ^ b j * a i j) • u j := by
    intro i
    funext x
    rw [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
    simp [a,u,b,ite_mul,mul_ite]
    exact (sub_eq_iff_eq_add'.mp (hr i x))
  simpa [Fintype.sum_sum_type,b] using weighted p m b u a A h
end HeightDet
