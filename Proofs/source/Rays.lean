import Pairs
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.NormNum.Prime
open Finset
namespace HeightCount
noncomputable section
abbrev Raw := (ℕ × ℕ) × (Fin 4 → ℕ)
def samples (n : ℕ) := pairs n ×ˢ Fintype.piFinset (fun _ : Fin 4 => box n)
def v (x : Raw) : Fin 5 → ℕ := Fin.cons x.1.2 x.2
def total (x : Raw) := x.1.1 + 143 * ∑ i, v x i
def ray (x : Raw) (i : Fin 5) : ℚ := (v x i : ℚ) / total x

theorem card_samples (n : ℕ) : n^6 ≤ 13*(samples n).card := by
  rw [samples,card_product,Fintype.card_piFinset]
  simp only [box_card,prod_const,card_univ,Fintype.card_fin]
  convert Nat.mul_le_mul_right (n^4) (many n) using 1 <;> ring

variable {n : ℕ} {x y : Raw}
theorem valid (h : x ∈ samples n) : x.1 ∈ pairs n := (mem_product.mp h).1
theorem first (h : x ∈ samples n) : 1 ≤ x.1.1 ∧ x.1.1 ≤ n :=
  mem_Icc.mp (mem_product.mp (mem_filter.mp (valid h)).1).1
theorem cop (h : x ∈ samples n) : x.1.1.Coprime x.1.2 := (mem_filter.mp (valid h)).2.1
theorem bounds (h : x ∈ samples n) (i : Fin 5) : v x i ∈ box n := by
  cases i using Fin.cases with
  | zero => exact (mem_product.mp (mem_filter.mp (valid h)).1).2
  | succ j => exact Fintype.mem_piFinset.mp (mem_product.mp h).2 j

theorem totalBounds (h : x ∈ samples n) : 0 < total x ∧ total x ≤ 716*n := by
  have a := first h
  have b : ∑ i, v x i ≤ 5*n := by
    simpa using (sum_le_sum (s := univ) (fun i _ => (mem_Icc.mp (bounds h i)).2))
  unfold total
  omega

theorem inside (x : Raw) (i : Fin 5) : 143 * v x i ≤ total x := by
  have z : v x i ≤ ∑ j, v x j := single_le_sum (f := v x) (fun j _ => Nat.zero_le _) (mem_univ i)
  unfold total
  omega

theorem unit (h : x ∈ samples n) : ∃ m k : ℤ, (total x : ℤ)*m = 1+143*k := by
  obtain ⟨_,a,b⟩ := (mem_filter.mp (valid h)).2
  have g : Nat.Coprime 143 x.1.1 := Nat.coprime_mul_iff_left.mpr
    ⟨(show Nat.Prime 11 by norm_num).coprime_iff_not_dvd.mpr a,
    (show Nat.Prime 13 by norm_num).coprime_iff_not_dvd.mpr b⟩
  have u := Nat.gcd_eq_gcd_ab 143 x.1.1
  rw [show Nat.gcd 143 x.1.1 = 1 from g] at u
  refine ⟨Nat.gcdB 143 x.1.1, (∑ i, (v x i : ℤ))*Nat.gcdB 143 x.1.1 - Nat.gcdA 143 x.1.1,?_⟩
  unfold total
  push_cast at *
  linarith

theorem uniqueRay (hx : x ∈ samples n) (hy : y ∈ samples n)
    (e : ray x = ray y) : x = y := by
  have ax := (totalBounds hx).1
  have ay := (totalBounds hy).1
  have d (i) : v x i * total y = v y i * total x := by
    have eq := (div_eq_div_iff (by exact_mod_cast ax.ne' : (total x : ℚ) ≠ 0)
      (by exact_mod_cast ay.ne' : (total y : ℚ) ≠ 0)).mp (congrFun e i)
    exact_mod_cast eq
  have a : x.1.1 * total y = y.1.1 * total x := by
    have eq := sum_congr (s₁ := univ) rfl fun i _ => d i
    rw [← sum_mul,← sum_mul] at eq
    have z : total x * total y = total y * total x := mul_comm _ _
    unfold total at *
    nlinarith
  have b : x.1.2 * total y = y.1.2 * total x := d 0
  have c : x.1.1 * y.1.2 = y.1.1 * x.1.2 := by
    apply Nat.eq_of_mul_eq_mul_right ax
    rw [mul_assoc,mul_assoc,← b, mul_left_comm,a]
    ring
  have f := Nat.dvd_antisymm ((cop hx).dvd_of_dvd_mul_right (c ▸ dvd_mul_right _ _ :
    x.1.1 ∣ y.1.1 * x.1.2)) ((cop hy).dvd_of_dvd_mul_right (c.symm ▸ dvd_mul_right _ _ :
    y.1.1 ∣ x.1.1 * y.1.2))
  rw [← f] at a
  have w := Nat.eq_of_mul_eq_mul_left (first hx).1 a
  have j (i) : v x i = v y i := Nat.eq_of_mul_eq_mul_right ax (by rw [← d,w])
  exact Prod.ext (Prod.ext f (j 0)) (funext fun i => j (Fin.succ i))
end
end HeightCount
