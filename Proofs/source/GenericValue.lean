import Values
import GenericGroup
import ValueTransfer
open Polynomial IntermediateField
namespace GenericSeven
noncomputable section
def N := (num (MvPolynomial.X : Fin 5 → A)).map inc
def M := (den (MvPolynomial.X : Fin 5 → A)).map inc

theorem genericValue {E : Type} [Field E] [Algebra K E] {s : E} (r : aeval s P = 0) :
    aeval s M ≠ 0 ∧ ∀ q : E, aeval s N = q * aeval s M →
      K⟮q⟯ = K⟮s⟯ ∧ (minpoly K q).natDegree = 7 ∧
      Nonempty ((minpoly K q).Gal ≃* Equiv.Perm (Fin 7)) ∧ q ∉ solvableByRad K E := by
  have dn : N.natDegree ≤ 6 := natDegree_map_le.trans (six _).1
  have dm : M.natDegree ≤ 6 := natDegree_map_le.trans (six _).2
  have inj := IsFractionRing.injective A K
  have h : eval 1 N ≠ 0 := by
    unfold N
    rw [eval_map,eval₂_at_one]
    exact (map_ne_zero_iff inc inj).mpr tests.1
  have z : eval 1 M = 0 := by rw [M,eval_map,eval₂_at_one,repeated,map_zero]
  have w : eval 0 M ≠ 0 := by
    unfold M
    rw [← map_zero inc,eval_map_apply,map_zero]
    exact (map_ne_zero_iff inc inj).mpr tests.2
  refine ⟨?_,fun _ e => transfer degree lower5040 dn dm h z w r e⟩
  intro he
  have a := genericS7.1
  have d := minpoly.dvd K s r
  have i : IsIntegral K s := (show IsAlgebraic K s from ⟨P,a.ne_zero,r⟩).isIntegral
  have v := (minpoly.irreducible i).associated_of_dvd a d
  have nm : M ≠ 0 := by intro e; exact w (by rw [e,eval_zero])
  have l := natDegree_le_of_dvd (dvd_trans v.symm.dvd (minpoly.dvd K s he)) nm
  rw [degree] at l
  omega
end
end GenericSeven
