import NormBox
import DivisorGrowth
open Finset
namespace NormCount
def rate (k : ℕ) := factorCost k * (4^k * k^k)^2
def cost (A : ℕ) := rate (3*A+1)
set_option maxHeartbeats 1800000

theorem uniform {D M : ℤ} {A n : ℕ} (hm : M ≠ 0) (hd : D ≠ 0)
    (hnz : 1 ≤ n) (height : M.natAbs ≤ n^A) (S : Finset Pair)
    (h : ∀ x ∈ S, norm D x = M)
    (box : ∀ x ∈ S, x.1.natAbs ≤ n^A ∧ x.2.natAbs ≤ n^A) :
    S.card ≤ cost A * n := by
  let k := 3*A+1
  have hk : 0 < k := Nat.succ_pos _
  have hn : 0 < n^A := lt_of_lt_of_le (Int.natAbs_pos.mpr hm) height
  have l := (expCost hk (Nat.log 2 (n^A))).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne'))
  have d := (divisorCost hk (Int.natAbs_ne_zero.mpr hm)).trans
    (Nat.mul_le_mul_left _ height)
  have b : S.card^k ≤ rate k * n^(3*A) := by
    apply (Nat.pow_le_pow_left (count hm hd S h box) k).trans
    rw [mul_pow,← pow_mul,mul_comm 2 k,pow_mul,mul_pow]
    apply (Nat.mul_le_mul d (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ l) 2)).trans
    unfold rate
    rw [mul_comm 3 A,pow_mul]
    exact le_of_eq (by ring)
  apply le_of_not_gt
  intro gt
  have t := Nat.pow_lt_pow_left gt hk.ne'
  rw [mul_pow] at t
  have u : rate k ≤ (rate k)^k := Nat.le_self_pow hk.ne' _
  have v : n^(3*A) ≤ n^k := Nat.pow_le_pow_right hnz (Nat.le_succ _)
  exact t.not_ge (b.trans (Nat.mul_le_mul u v))
#print axioms uniform
end NormCount
