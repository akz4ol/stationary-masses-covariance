import GramGlobal
import Mathlib.Data.Nat.Log
open Finset
namespace NormCount
variable {k n : ℕ}

theorem expCost (hk : 0 < k) (i : ℕ) : (i+1)^k ≤ k^k * 2^i := by
  have l : i+1 ≤ k * (i/k+1) := by
    have h := Nat.mod_add_div i k
    have t := Nat.mod_lt i hk
    rw [mul_add,mul_one]
    omega
  have u : i/k+1 ≤ 2^(i/k) := Nat.lt_two_pow_self
  have v := Nat.div_mul_le_self i k
  calc
    _ ≤ (k * 2^(i/k))^k := Nat.pow_le_pow_left (l.trans (Nat.mul_le_mul_left _ u)) _
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) v)

def factorCost (k : ℕ) := (k^k)^(2^k)

theorem divisorCost (hk : 0 < k) (hn : n ≠ 0) :
    n.divisors.card^k ≤ factorCost k * n := by
  let f (p : ℕ) := if p < 2^k then k^k else 1
  have step (p) (hp : p ∈ n.primeFactors) : (n.factorization p+1)^k ≤ f p * p^n.factorization p := by
    unfold f
    split
    · exact (expCost hk _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
    next h =>
      rw [one_mul]
      apply (Nat.pow_le_pow_left (show n.factorization p+1 ≤ 2^n.factorization p
        from Nat.lt_two_pow_self) k).trans
      rw [← pow_mul,mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt h) _
  have fc : ∏ p ∈ n.primeFactors, f p ≤ factorCost k := by
    unfold f factorCost
    rw [← prod_filter,prod_const]
    apply Nat.pow_le_pow_right (by positivity)
    exact (card_le_card (t := range (2^k)) (fun i hi =>
      mem_range.mpr (mem_filter.mp hi).2)).trans (card_range _).le
  rw [Nat.card_divisors hn,← prod_pow]
  apply (prod_le_prod' step).trans
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
  exact Nat.mul_le_mul_right _ fc
#print axioms divisorCost
end NormCount
