import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
open Finset
namespace HeightCount
noncomputable section

theorem primes (m j : ℕ) (hm : 0 < m) :
    ∃ s : Finset ℕ, s.card = j ∧ ∀ p ∈ s, Nat.Prime p ∧ m < p ∧ p ≤ 2^j*m := by
  induction j with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨s,card,e⟩ := ih
    obtain ⟨p,hp,gt,up⟩ := Nat.exists_prime_lt_and_le_two_mul (2^j*m) (by positivity)
    have np : p ∉ s := fun h => gt.not_ge (e p h).2.2
    refine ⟨insert p s,by rw [card_insert_of_notMem np,card],fun r hr => ?_⟩
    rw [pow_succ',mul_assoc]
    rcases mem_insert.mp hr with rfl|h
    · exact ⟨hp,lt_of_le_of_lt (Nat.le_mul_of_pos_left m (by positivity)) gt,up⟩
    obtain ⟨a,b,c⟩ := e r h
    exact ⟨a,b,by omega⟩

theorem avoid {m j : ℕ} {s : Finset ℕ} (card : s.card = j+1)
    (e : ∀ p ∈ s, Nat.Prime p ∧ m < p ∧ p ≤ 2^(j+1)*m)
    {z : ℤ} (nz : z ≠ 0) (small : z.natAbs ≤ m^(j+1)) :
    ∃ p ∈ s, (z : ZMod p) ≠ 0 := by
  by_contra! h
  have div : (∏ p ∈ s, p) ∣ z.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_prod,Int.natCast_natAbs,dvd_abs]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq ne
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (e p hp).1 (e q hq).1).mpr ne)
    · intro p hp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp (h p hp)
  have lt : m^(j+1) < ∏ p ∈ s, p := by
    calc
      _ < (m+1)^(j+1) := Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
      _ = ∏ _p ∈ s, (m+1) := by rw [prod_const,card]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (e p hp).2.1)
  exact lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr nz) div).trans small)
end
end HeightCount
