import SimpleTangent
open Polynomial
namespace Sectional
variable {K : Type} [Field K] [IsAlgClosed K]

theorem avoid {f q r : K[X]} (nf : f ≠ 0)
    (base : ∀ x : K, f.eval x = 0 → q.eval x = 0 → r.eval x ≠ 0) :
    ∃ t : K, IsCoprime f (q + C t * r) := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
    (f.roots.toFinset.image fun x => - q.eval x / r.eval x)
  refine ⟨t,(isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr ?_⟩
  intro x
  change f.eval x ≠ 0 ∨ (q + C t * r).eval x ≠ 0
  by_contra! h
  obtain ⟨a,b⟩ := h
  rw [eval_add,eval_mul,eval_C] at b
  have nr : r.eval x ≠ 0 := by
    intro z
    rw [z,mul_zero,add_zero] at b
    exact base x a b z
  apply ht
  refine Finset.mem_image.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots nf).mpr a),?_⟩
  exact (div_eq_iff nr).mpr (neg_eq_of_add_eq_zero_right b)
end Sectional
