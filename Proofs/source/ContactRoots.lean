import ContactVanish
import ContactGuard
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1800000
variable {K : Type} [Field K]
theorem listProd (l : List K) (n : ℕ) (h : l.length = n) :
    ∃ z : Fin n → K, ((l : Multiset K).map (fun x => X-C x)).prod =
      ∏ j, (X-C (z j)) := by
  subst n
  refine ⟨l.get,?_⟩
  rw [Multiset.map_coe,Multiset.prod_coe,← Fin.prod_ofFn]
  have t := List.ofFn_getElem_eq_map l (fun x => X-C x)
  exact congrArg List.prod t.symm

theorem ordered (a : K[X]) (d : a.natDegree = 7) (s : a.Splits) :
    ∃ z : Seven → K, a = C (a.coeff 7) * ∏ j, (X-C (z j)) := by
  obtain ⟨z,h⟩ := listProd a.roots.toList 7 (by
    rw [Multiset.length_toList,← s.natDegree_eq_card_roots,d])
  rw [Multiset.coe_toList] at h
  refine ⟨z,?_⟩
  calc a = _ := s.eq_prod_roots
       _ = _ := by rw [h,leadingCoeff,d]

theorem evalRoot {a : K[X]} {z : Seven → K} {d : K}
    (h : a = C d * ∏ j, (X-C (z j))) (i : Seven) : a.eval (z i) = 0 := by
  rw [h,eval_mul,eval_prod]
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp))

theorem productOfNodes {a : K[X]} {z : Seven → K} (n : denom z ≠ 0)
    (h : ∀ i, a.eval (z i) = 0) (d : a.natDegree ≤ 7) :
    a = C (a.coeff 7) * ∏ j, (X-C (z j)) := by
  let p := ∏ j, (X-C (z j))
  have size : p.natDegree = 7 := by
    unfold p
    rw [natDegree_finsetProd_X_sub_C_eq_card,card_univ,Fintype.card_fin]
  obtain ⟨x,hx⟩ := Sectional.eliminate size d
  have zero : a-C x*p = 0 := by
    apply sevenEq n hx (by simp)
    intro i
    have e : p.eval (z i) = 0 := evalRoot (d := 1) (z := z) (by simp [p]) i
    rw [eval_sub,h,eval_mul,e,mul_zero,sub_self,eval_zero]
  have eq := sub_eq_zero.mp zero
  have m : p.Monic := monic_prod_X_sub_C _ _
  have t : a.coeff 7 = x := by rw [eq,coeff_C_mul,← size,m.coeff_natDegree,mul_one]
  rw [t]
  exact eq
#print axioms ordered
#print axioms productOfNodes
end
end TraceSeven.Contact
