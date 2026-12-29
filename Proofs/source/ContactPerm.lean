import ContactProduct
open Finset Polynomial
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1800000
variable {K : Type} [CommRing K]
theorem permErase (g : Equiv.Perm Seven) (i : Seven) (f : Seven → K) :
    (∏ j ∈ univ.erase i, f (g j)) = ∏ j ∈ univ.erase (g i), f j := by
  apply prod_bij (fun j _ => g j)
  · simp
  · exact fun _ _ _ _ h => g.injective h
  · intro j hj
    refine ⟨g.symm j,?_,g.apply_symm_apply _⟩
    simpa [Equiv.symm_apply_eq] using hj
  · intros; rfl
theorem permOmit (g : Equiv.Perm Seven) (z : Seven → K) (i : Seven) (x : K) :
    exceptProd (z ∘ g) i x = exceptProd z (g i) x := permErase g i (fun j => x-z j)
theorem permDenom (g : Equiv.Perm Seven) (z : Seven → K) :
    denom (z ∘ g) = denom z := by
  simp only [denom,permOmit,Function.comp_apply]
  exact Equiv.prod_comp g (fun j => exceptProd z j (z j))
theorem permInterp (g : Equiv.Perm Seven) (z b : Seven → K) (e : Mask) (x : K) :
    interp (z ∘ g) (b ∘ g) (e ∘ g) x = interp z b e x := by
  have h (i : Seven) : basis (z ∘ g) i x = basis z (g i) x := by
    simp only [basis,permOmit,Function.comp_apply]
    rw [permErase g i (fun j => exceptProd z j (z j))]
  simp only [interp,h]
  exact Equiv.sum_comp g (fun j => weight e j * b j * basis z j x)
theorem permActive (g : Equiv.Perm Seven) (e : Mask) (h : e ∈ active) :
    e ∘ g ∈ active := by
  simp only [active,mem_filter,mem_univ,true_and,Function.comp_apply] at *
  intro c
  apply h
  intro i
  simpa using (c (g.symm i)).trans (c (g.symm 0)).symm
theorem permWitness (g : Equiv.Perm Seven) (a b r : K[X]) (z : Seven → K) :
    witness a b r (z ∘ g) = witness a b r z := by
  rw [witness,witness,permDenom]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp g (fun i => b.eval (z i))]
  congr 1
  symm
  apply prod_bij (fun e _ => e ∘ g)
  · exact fun e h => permActive g e h
  · intro e _ d _ h
    funext i
    simpa using congrFun h (g.symm i)
  · intro e h
    exact ⟨e ∘ g.symm,permActive _ _ h,by funext i; simp⟩
  · intro e _
    unfold atom
    rw [permDenom]
    have eq := funext (fun i : Fin 5 => permInterp g z (fun j => b.eval (z j)) e (sites K i))
    exact congrArg (fun d => obstruction _ _ _ d (denom z)) eq.symm
#print axioms permWitness
end
end TraceSeven.Contact
