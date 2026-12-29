import ArcCover
import RichClass
open Finset HeightDet
namespace NormCount
noncomputable section
set_option exponentiation.threshold 5000
set_option maxHeartbeats 1800000

theorem modulusSize {f : Form} {n : ℕ} (h : bounded f n) (hn : 2 ≤ n) :
    f.modulus.natAbs ≤ n^902 := by
  obtain ⟨a,b,_,u,v,_,l,_⟩ := h
  have t : size n 1 2 := by simp [size]; omega
  exact ((t.mul l).mul ((a.mul v).sub (b.mul u) hn)).nat

theorem fourth {A C x n m t : ℕ} (p : A ≠ 0)
    (u : m ≤ n^A) (d : x^(4*A) ≤ C*m) (b : t ≤ x*2) :
    t^4 ≤ 2^4*C*n := by
  have est : x^4 ≤ C*n := by
    apply le_of_not_gt
    intro gt
    have z := Nat.pow_lt_pow_left gt p
    rw [mul_pow,← pow_mul] at z
    exact z.not_ge (d.trans (Nat.mul_le_mul (Nat.le_self_pow p _) u))
  apply (Nat.pow_le_pow_left b 4).trans
  rw [mul_pow,mul_comm _ (2^4),mul_assoc]
  exact Nat.mul_le_mul_left _ est

def arcRate (A : ℕ) := 2^4*factorCost (4*A)
theorem divisorFourth {A m n t : ℕ} (p : A ≠ 0) (u : m ≤ n^A) (hm : m ≠ 0)
    (b : t ≤ m.divisors.card*2) : t^4 ≤ arcRate A*n :=
  fourth p u (divisorCost (by positivity) hm) b

theorem arcSize {f : Form} {n : ℕ} (h : f.parabolic) (k : f.det ≠ 0)
    (hn : 2 ≤ n) (b : bounded f n) (S : Finset Pair) (sn : S.Nonempty)
    (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11 ∧ f.on u) :
    ∃ T : Finset Arc, T.card^4 ≤ arcRate 902*n ∧
      (∀ w ∈ T, w.regular) ∧
      ∀ p ∈ S, ∃ w ∈ T, ∃ j, |j| ≤ 2*(n:ℤ)^6 ∧ w.atZ j = p := by
  obtain ⟨T,t,r,w⟩ := arcCover h k (by omega) S sn pts
  refine ⟨T,?_,r,w⟩
  have u := modulusSize b hn
  have m := Int.natAbs_ne_zero.mpr (Form.nz h k)
  exact divisorFourth (by decide : 902 ≠ 0) u m t
#print axioms arcSize
end
end NormCount
