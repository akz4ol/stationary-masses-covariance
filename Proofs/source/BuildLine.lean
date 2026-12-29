import Avoid
import BranchData
open Polynomial SevenPencil
namespace Sectional
noncomputable section
variable {K : Type} [Field K] [CharZero K]
  (L : Type) [Field L] [IsAlgClosed L] [Algebra (T K) L] [Algebra K L]
  [IsScalarTower K (T K) L] [Algebra.IsAlgebraic (T K) L]

def shift (f : K[X]) :=
  taylor (algebraMap (T K) L RatFunc.X) (f.map (algebraMap K L))

theorem buildLine {p q r : K[X]} (hp : p.natDegree = 7) (hq : q.natDegree ≤ 6)
    (hr : r.natDegree ≤ 6) (nq : q ≠ 0) (nr : r ≠ 0)
    (co : IsCoprime p q) (free : ¬ ∃ a : K, r = C a * q) :
    ∃ (D : Data L) (t : L), D.B = shift L q + C t * shift L r ∧
      X^2 * D.G = taylor (algebraMap (T K) L RatFunc.X)
        ((tangent p q r).map (algebraMap (T K) L)) := by
  obtain ⟨G,e,dg,sg,g0⟩ := simpleTangent L hp hq hr nq nr co free
  have nf : X^2 * G ≠ 0 := mul_ne_zero (by simp) (by intro z; simp [z] at dg)
  have base : ∀ x : L, (X^2 * G).eval x = 0 → (shift L q).eval x = 0 →
      (shift L r).eval x ≠ 0 := by
    intro x a b c
    rw [← e,taylor_eval,eval_map,← aeval_def] at a
    rw [shift,taylor_eval,eval_map,← aeval_def] at b c
    have nz : wr q r ≠ 0 := by
      intro z
      apply free
      apply wrConst nq
      rw [show wr r q = - wr q r by unfold wr; ring,z,neg_zero]
    have na : atT L (wr q r) ≠ 0 :=
      (_root_.map_ne_zero (algebraMap (T K) L)).mpr (neP nz)
    simp only [tangent,map_add,evalTerm,b,c,mul_zero,add_zero] at a
    exact (aeval_ne_zero_of_isCoprime co _).resolve_right (not_not.mpr b)
      ((mul_eq_zero.mp a).resolve_left na)
  obtain ⟨t,h⟩ := avoid nf base
  have bd : (shift L q + C t * shift L r).natDegree ≤ 6 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [shift,natDegree_taylor,natDegree_map]; exact hq
    · apply (natDegree_C_mul_le _ _).trans
      rw [shift,natDegree_taylor,natDegree_map]; exact hr
  have b0 : (shift L q + C t * shift L r).eval 0 ≠ 0 := by
    have hz : aeval (0:L) (X^2 * G) = 0 := by simp
    exact (aeval_ne_zero_of_isCoprime h 0).resolve_left (not_not.mpr hz)
  exact ⟨⟨G,_,dg,bd,sg,h,g0,b0⟩,t,rfl,e.symm⟩
end
end Sectional
