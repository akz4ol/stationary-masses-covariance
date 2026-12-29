import ContactNodes
open Polynomial FixedMass Finset
namespace TraceSeven.Check
noncomputable section
local instance prime37Coeff : Fact (Nat.Prime 37) := ⟨by decide⟩
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem eight (f g : K[X]) (a : f.natDegree ≤ 7) (b : g.natDegree ≤ 7)
    (e : ∀ i : Fin 8, f.eval (i.val:K) = g.eval (i.val:K)) : f = g := by
  by_contra n
  have h : Function.Injective (fun i : Fin 8 => (i.val:K)) := by
    change ∀ ⦃i j : Fin 8⦄, (i.val:K) = j.val → i = j
    decide +kernel
  have u : univ.image (fun i : Fin 8 => (i.val:K)) ⊆ (f-g).roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr n)).mpr
      (by rw [IsRoot.def,eval_sub,e,sub_self]))
  have t := (card_le_card u).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le f g).trans (max_le a b))))
  rw [card_image_of_injective _ h,card_univ,Fintype.card_fin] at t
  contradiction

def expansion (f : Fin 8 → K) : K[X] := C (f 0)*X^0 + C (f 1)*X^1 + C (f 2)*X^2 + C (f 3)*X^3 + C (f 4)*X^4 + C (f 5)*X^5 + C (f 6)*X^6 + C (f 7)*X^7

theorem size8 (f : Fin 8 → K) : (expansion f).natDegree ≤ 7 := by
  unfold expansion
  repeat' apply natDegree_add_le_of_degree_le
  all_goals exact (natDegree_C_mul_le _ _).trans (by simp)

theorem top8 (f : Fin 8 → K) : (expansion f).coeff 7 = f 7 ∧ (expansion f).coeff 6 = f 6 := by
  simp [expansion]

def cp : Fin 8 → K := ![8,12,34,3,27,28,21,10]
def cq : Fin 8 → K := ![32,10,25,7,29,1,23,27]
theorem smallP (x y z : K) : (P 15 30 30 x y z).natDegree ≤ 7 := GenericSeven.degreeBound _
theorem expansions :
    P (15:K) 30 30 1 0 0 = expansion cp ∧ P (15:K) 30 30 0 1 0 = expansion cq := by
  constructor
  · apply eight _ _ (smallP _ _ _) (size8 _)
    simp only [valueEq,expansion,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    decide +kernel
  apply eight _ _ (smallP _ _ _) (size8 _)
  simp only [valueEq,expansion,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  decide +kernel
#print axioms expansions
end
end TraceSeven.Check
