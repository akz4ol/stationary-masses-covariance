import StationaryTangent
open Polynomial
namespace Sectional
noncomputable section
variable {K : Type} [Field K]

theorem termAt (a p : K[X]) :
    (term a p).eval RatFunc.X = liftP a * liftP p := by
  rw [term,eval_mul,eval_C,eval_map,← aeval_def,RatFunc.aeval_X_left_eq_algebraMap]

theorem termD (a p : K[X]) : derivative (term a p) = term a (derivative p) := by
  rw [term,derivative_C_mul,derivative_map]; rfl

theorem contact (p q r : K[X]) :
    (tangent p q r).eval RatFunc.X = 0 ∧
    (derivative (tangent p q r)).eval RatFunc.X = 0 ∧
    (derivative (derivative (tangent p q r))).eval RatFunc.X = liftP (det p q r) := by
  simp only [tangent,map_add,termD,eval_add,termAt,det,wr,map_sub,map_mul]
  refine ⟨?_,?_,trivial⟩ <;> ring

theorem termLow (a p : K[X]) : (term a p).natDegree ≤ p.natDegree :=
  (natDegree_C_mul_le _ _).trans natDegree_map_le

theorem tangentDegree {p q r : K[X]} [CharZero K] (hp : p.natDegree = 7)
    (hq : q.natDegree ≤ 6) (hr : r.natDegree ≤ 6) (nq : q ≠ 0)
    (free : ¬ ∃ a : K, r = C a * q) : (tangent p q r).natDegree = 7 := by
  have nz : wr q r ≠ 0 := by
    intro e
    apply free
    apply wrConst nq
    rw [show wr r q = - wr q r by unfold wr; ring,e,neg_zero]
  have top : (term (wr q r) p).natDegree = 7 := by
    rw [term,natDegree_C_mul (neP nz),natDegree_map,hp]
  have l := (termLow (wr r p) q).trans hq
  have m := (termLow (wr p q) r).trans hr
  rw [tangent,add_assoc,natDegree_add_eq_left_of_natDegree_lt,top]
  exact lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
end
end Sectional
