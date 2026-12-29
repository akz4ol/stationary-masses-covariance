import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
open Finset
namespace HeightCount
noncomputable section

def box (n : ℕ) := Icc 1 n
@[simp] theorem box_card (n : ℕ) : (box n).card = n := by simp [box]

def multiples (n k : ℕ) := (box (n/k)).image (k * ·)
theorem mult_mem {n k a : ℕ} (h : a ∈ box n) (ha : k ∣ a) : a ∈ multiples n k := by
  obtain ⟨a,b⟩ := mem_Icc.mp h
  obtain ⟨m,rfl⟩ := ha
  have hk : 0 < k := Nat.pos_of_mul_pos_right a
  exact mem_image.mpr ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left a,
    (Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])⟩,rfl⟩

theorem size (n k : ℕ) : (multiples n k).card ≤ n/k :=
  card_image_le.trans_eq (box_card _)

theorem reciprocal (n : ℕ) :
    (∑ k ∈ Icc 2 n, ((n/k : ℕ) : ℚ)^2) ≤ 3/4 * (n : ℚ)^2 := by
  have aux (m : ℕ) :
      (∑ k ∈ Icc 3 (m+2), ((n/k : ℕ) : ℚ)^2) ≤ (n : ℚ)^2 * (1/2-1/(m+2:ℚ)) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show m+1+2 = (m+2)+1 by omega, sum_Icc_succ_top (by omega)]
      have e : ((n/(m+2+1) : ℕ) : ℚ) * (m+2+1:ℚ) ≤ n := by
        exact_mod_cast Nat.div_mul_le_self n (m+2+1)
      have u := (le_div_iff₀ (by positivity : (0:ℚ)<m+2+1)).mpr e
      have v := pow_le_pow_left₀ (by positivity) u 2
      push_cast
      apply (add_le_add ih v).trans
      field_simp
      nlinarith [sq_nonneg (n : ℚ)]
  match n with
  | 0 => norm_num
  | 1 => norm_num
  | m+2 =>
    rw [show Icc 2 (m+2) = insert 2 (Icc 3 (m+2)) by ext; simp; omega,
      sum_insert (by simp)]
    have v : (((m+2)/2 : ℕ) : ℚ) ≤ ((m+2:ℕ) : ℚ)/2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (m+2) 2
    apply (add_le_add (pow_le_pow_left₀ (by positivity) v 2) (aux m)).trans
    have z : (0:ℚ) ≤ ((m+2:ℕ) : ℚ)^2 * (1/(m+2:ℚ)) := by positivity
    linarith

def pairs (n : ℕ) := ((box n) ×ˢ (box n)).filter fun p =>
  p.1.Coprime p.2 ∧ ¬ 11 ∣ p.1 ∧ ¬ 13 ∣ p.1

theorem many (n : ℕ) : n^2 ≤ 13*(pairs n).card := by
  let s := (Icc 2 n).biUnion fun k => multiples n k ×ˢ multiples n k
  have hs : (s.card : ℚ) ≤ 3/4 * (n : ℚ)^2 := by
    apply le_trans _ (reciprocal n)
    have u : s.card ≤ ∑ k ∈ Icc 2 n, (n/k)^2 := by
      refine card_biUnion_le.trans (sum_le_sum fun k _ => ?_)
      rw [card_product,sq]
      exact Nat.mul_le_mul (size _ _) (size _ _)
    exact_mod_cast u
  have cov : box n ×ˢ box n ⊆ ((pairs n ∪ s) ∪ (multiples n 11 ×ˢ box n)) ∪
      (multiples n 13 ×ˢ box n) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    by_cases h₁ : 13 ∣ a
    · exact mem_union_right _ (mem_product.mpr ⟨mult_mem ha h₁,hb⟩)
    apply mem_union_left
    by_cases h₂ : 11 ∣ a
    · exact mem_union_right _ (mem_product.mpr ⟨mult_mem ha h₂,hb⟩)
    apply mem_union_left
    by_cases c : a.Coprime b
    · exact mem_union_left _ (mem_filter.mpr ⟨h,c,h₂,h₁⟩)
    apply mem_union_right
    change a ∈ box n at ha
    have aa := mem_Icc.mp ha
    have g := Nat.gcd_pos_of_pos_left b aa.1
    unfold Nat.Coprime at c
    exact mem_biUnion.mpr ⟨a.gcd b,mem_Icc.mpr ⟨by omega,(Nat.gcd_le_left b aa.1).trans aa.2⟩,
      mem_product.mpr ⟨mult_mem ha (Nat.gcd_dvd_left _ _),mult_mem hb (Nat.gcd_dvd_right _ _)⟩⟩
  have u := (card_le_card cov).trans (card_union_le _ _)
  have v := card_union_le (pairs n ∪ s) (multiples n 11 ×ˢ box n)
  have w := card_union_le (pairs n) s
  rw [card_product,box_card,card_product,box_card] at u
  rw [card_product,box_card] at v
  have s₁ := Nat.mul_le_mul_right n ((Nat.mul_le_mul_right 11 (size n 11)).trans (Nat.div_mul_le_self n 11))
  have s₂ := Nat.mul_le_mul_right n ((Nat.mul_le_mul_right 13 (size n 13)).trans (Nat.div_mul_le_self n 13))
  have ht : 4*s.card ≤ 3*n^2 := by
    have t : 4*(s.card:ℚ) ≤ 3*(n:ℚ)^2 := by linarith
    exact_mod_cast t
  linarith [Nat.zero_le (pairs n).card]
end
end HeightCount
