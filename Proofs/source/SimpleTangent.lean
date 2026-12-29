import Residual
open Polynomial
namespace Sectional
variable {K : Type} [Field K] [CharZero K]
  (L : Type) [Field L] [IsAlgClosed L] [Algebra (T K) L] [Algebra K L]
  [IsScalarTower K (T K) L] [Algebra.IsAlgebraic (T K) L]

theorem simpleTangent {p q r : K[X]} (hp : p.natDegree = 7) (hq : q.natDegree ≤ 6)
    (hr : r.natDegree ≤ 6) (nq : q ≠ 0) (nr : r ≠ 0)
    (co : IsCoprime p q) (free : ¬ ∃ a : K, r = C a * q) :
    ∃ G : L[X], taylor (algebraMap (T K) L RatFunc.X)
        ((tangent p q r).map (algebraMap (T K) L)) = X^2 * G ∧
        G.natDegree = 5 ∧ G.Separable ∧ G.eval 0 ≠ 0 := by
  obtain ⟨a,b,c⟩ := contact p q r
  apply shifted
  · rw [natDegree_map,tangentDegree hp hq hr nq free]
  · rw [eval_map,eval₂_at_apply,a,map_zero]
  · rw [derivative_map,eval_map,eval₂_at_apply,b,map_zero]
  · rw [derivative_map,derivative_map,eval_map,eval₂_at_apply,c]
    exact (_root_.map_ne_zero _).mpr (neP (detNe hp hq hr nq free))
  · intro y h g
    rw [eval_map,← aeval_def] at h
    rw [derivative_map,eval_map,← aeval_def] at g
    exact unique hp hq hr nq nr co free (Algebra.IsIntegral.isIntegral y) h g
end Sectional
