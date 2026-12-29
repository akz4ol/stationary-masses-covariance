import ContactProduct
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1800000
theorem injectNodes {z : Seven → K} (n : denom z ≠ 0) : Function.Injective z := by
  intro i j e
  by_contra h
  apply n
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,mem_univ j⟩)
    (sub_eq_zero.mpr e))

theorem sevenEq {z : Seven → K} (n : denom z ≠ 0) {p q : K[X]}
    (a : p.natDegree ≤ 6) (b : q.natDegree ≤ 6)
    (h : ∀ i, p.eval (z i) = q.eval (z i)) : p = q := by
  classical
  by_contra e
  have u : univ.image z ⊆ (p-q).roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr e)).mpr
      (by rw [IsRoot.def,eval_sub,h,sub_self]))
  have t := (card_le_card u).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le p q).trans (max_le a b))))
  rw [card_image_of_injective _ (injectNodes n),card_univ,Fintype.card_fin] at t
  contradiction

def lag (z b : Seven → K) (e : Mask) : K[X] :=
  ∑ i, C (weight e i * b i * ∏ j ∈ univ.erase i, exceptProd z j (z j)) *
    ∏ j ∈ univ.erase i, (X - C (z j))

theorem lagEval (z b : Seven → K) (e : Mask) (x : K) :
    (lag z b e).eval x = interp z b e x := by
  simp only [lag,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,interp,basis,
    mul_assoc]
  rfl

theorem lagSize (z b : Seven → K) (e : Mask) : (lag z b e).natDegree ≤ 6 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin]

theorem reproduce {z : Seven → K} (n : denom z ≠ 0) (b : Seven → K) (e : Mask)
    (p : K[X]) (d : p.natDegree ≤ 6) (h : ∀ i, p.eval (z i) = weight e i * b i)
    (x : K) : interp z b e x = denom z * p.eval x := by
  have t : lag z b e = C (denom z)*p := by
    apply sevenEq n (lagSize _ _ _) ((natDegree_C_mul_le _ _).trans d)
    intro i
    rw [lagEval,interpAt,eval_mul,eval_C,h,mul_comm]
  rw [← lagEval,t,eval_mul,eval_C]
#print axioms reproduce
end
end TraceSeven.Contact
