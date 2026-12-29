import CurvePrime
import Primes
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
def curveCost (F : Bi) (d A : ℕ) := (A+1) * (2^(A+1) * (F.natDegree * bound F d))

theorem smoothCount {F : Bi} {d n A : ℕ} (ok : LargeCurve F d)
    (hn : Nat.factorial 72 ≤ n)
    (S : Finset (ℤ × ℤ)) (good : ∀ u ∈ S, goodPoint F n u)
    (regular : ∀ u ∈ S, dy F u ≠ 0 ∧ (dy F u).natAbs ≤ n^A) :
    S.card ≤ curveCost F d A * n^4 := by
  have pos := (Nat.factorial_pos 72).trans_le hn
  obtain ⟨s,h,e⟩ := HeightCount.primes (n^4) (A+1) (by positivity)
  let T (p : ℕ) := S.filter fun u => (dy F u : ZMod p) ≠ 0
  have sub : S ⊆ s.biUnion T := by
    intro u hu
    have a : (dy F u).natAbs ≤ (n^4)^(A+1) := by
      rw [← pow_mul]
      exact (regular u hu).2.trans (Nat.pow_le_pow_right pos (by omega))
    obtain ⟨p,hp,t⟩ := HeightCount.avoid h e (regular u hu).1 a
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,t⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ s, 2^(A+1)*n^4*(F.natDegree * bound F d) := by
      apply sum_le_sum
      intro p hp
      have : Fact p.Prime := ⟨(e p hp).1⟩
      apply (countMod ok hn (e p hp).2.1 (T p)
        (fun u hu => good _ (mem_filter.mp hu).1) (fun u hu => (mem_filter.mp hu).2)).trans
      exact Nat.mul_le_mul_right _ (e p hp).2.2
    _ = _ := by rw [sum_const,h,smul_eq_mul,curveCost]; ring
#print axioms smoothCount
end
end HeightDet
