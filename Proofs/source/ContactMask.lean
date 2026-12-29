import ContactUnique
import Adapt
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {A B R D : ℚ[X]} {q : Code}
theorem Frame.noConstant (u : Frame A B R) (s : solves A B R D q)
    (d : A.natDegree = 7) (f : ℚ →+* K) {z : Seven → K} (n : denom z ≠ 0)
    (h : ∀ i, (A.map f).eval (z i) = 0) (y : ℚ)
    (e : ∀ i, (D.map f).eval (z i) = f y * (B.map f).eval (z i)) : False := by
  have b := u.top
  obtain ⟨x,hx⟩ := Sectional.eliminate d ((natDegree_sub_le D (C y*B)).trans
    (max_le (u.bound s) ((natDegree_C_mul_le _ _).trans (by omega))))
  have t : D-C y*B-C x*A = 0 := by
    apply Polynomial.map_injective f f.injective
    rw [Polynomial.map_zero]
    apply sevenEq n (natDegree_map_le.trans hx) (by simp)
    intro i
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
      eval_sub,eval_mul,eval_C,e,h,mul_zero,sub_self,eval_zero]
  exact u.notLine s x y (by linear_combination t)

theorem Frame.signs (u : Frame A B R) (s : solves A B R D q)
    (d : A.natDegree = 7) (f : ℚ →+* K) {z : Seven → K} (n : denom z ≠ 0)
    (h : ∀ i, (A.map f).eval (z i) = 0) :
    ∃ e ∈ active, ∀ i, (D.map f).eval (z i) = weight e i * (B.map f).eval (z i) := by
  classical
  let e : Mask := fun i => decide ((D.map f).eval (z i) = (B.map f).eval (z i))
  have t (i : Seven) : (D.map f).eval (z i) = weight e i * (B.map f).eval (z i) := by
    have eq := congrArg (fun p : ℚ[X] => (p.map f).eval (z i)) s.2
    simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,eval_pow,
      eval_add,eval_mul,h,zero_mul,add_zero] at eq
    simp only [weight,e,decide_eq_true_eq]
    split
    · simpa using (by assumption : (D.map f).eval (z i) = (B.map f).eval (z i))
    · simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_left (by assumption)
  refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,t⟩
  intro a
  apply u.noConstant s d f n h (weight e 0)
  intro i
  rw [t]
  simp only [weight,a i,apply_ite f,map_one,map_neg]
#print axioms Frame.signs
end
end TraceSeven.Contact
