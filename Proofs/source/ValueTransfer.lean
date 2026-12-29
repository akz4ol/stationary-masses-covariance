import Maximal
open Polynomial Module IntermediateField
namespace GenericSeven
noncomputable section
set_option maxHeartbeats 1500000

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem transfer {p N M : F[X]} (d : p.natDegree = 7)
    (b : 5040 ≤ finrank F p.SplittingField)
    (n : N.natDegree ≤ 6) (m : M.natDegree ≤ 6)
    (h : N.eval 1 ≠ 0) (z : M.eval 1 = 0) (w : M.eval 0 ≠ 0)
    {s q : E} (r : aeval s p = 0) (e : aeval s N = q * aeval s M) :
    F⟮q⟯ = F⟮s⟯ ∧ (minpoly F q).natDegree = 7 ∧
    Nonempty ((minpoly F q).Gal ≃* Equiv.Perm (Fin 7)) ∧ q ∉ solvableByRad F E := by
  have ip := irreducible p d.le b
  have i : IsIntegral F s := (show IsAlgebraic F s from ⟨p,ip.ne_zero,r⟩).isIntegral
  have dv := minpoly.dvd F s r
  have ds : (minpoly F s).natDegree = 7 := by
    have a := (minpoly.irreducible i).associated_of_dvd ip dv
    exact (le_antisymm (natDegree_le_of_dvd dv ip.ne_zero)
      (natDegree_le_of_dvd a.symm.dvd (minpoly.ne_zero i))).trans d
  have small (P : F[X]) (a : P.natDegree ≤ 6) (u : aeval s P = 0) : P = 0 := by
    by_contra ne
    have l := natDegree_le_of_dvd (minpoly.dvd F s u) ne
    omega
  have den : aeval s M ≠ 0 := by
    intro t
    exact w (by rw [small M m t,eval_zero])
  have mem (P : F[X]) : aeval s P ∈ F⟮s⟯ := by
    let x : F⟮s⟯ := ⟨s,mem_adjoin_simple_self _ _⟩
    have t := aeval_algHom_apply (F⟮s⟯).val x P
    change aeval s P = _ at t
    rw [t]
    exact (aeval x P).property
  have u : q ∈ F⟮s⟯ := by
    rw [← (div_eq_iff den).mpr e]
    exact div_mem (mem N) (mem M)
  have := IntermediateField.adjoin.finiteDimensional i
  have j : IsIntegral F q := IntermediateField.isIntegral_iff.mp
    (IsIntegral.of_finite F (⟨q,u⟩ : F⟮s⟯))
  have sub : F⟮q⟯ ≤ F⟮s⟯ := adjoin_simple_le_iff.mpr u
  have sz : finrank F F⟮s⟯ = 7 := (IntermediateField.adjoin.finrank i).trans ds
  have fac := IntermediateField.finrank_dvd_of_le_right sub
  rw [sz] at fac
  have eq : finrank F F⟮q⟯ = 7 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp fac with l|l
    · have base : q ∈ (⊥ : IntermediateField F E) :=
        (IntermediateField.finrank_eq_one_iff.mp l) ▸ mem_adjoin_simple_self F q
      obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp base
      have a₁ : (N - C a * M).natDegree ≤ 6 :=
        (natDegree_sub_le _ _).trans (max_le n (natDegree_mul_le.trans (by simpa using m)))
      have a₂ := small _ a₁ (by rw [map_sub,map_mul,aeval_C,e,sub_self])
      exact (h (by rw [sub_eq_zero.mp a₂,eval_mul,z,mul_zero])).elim
    exact l
  have same := IntermediateField.eq_of_le_of_finrank_eq sub (eq.trans sz.symm)
  have deg := (IntermediateField.adjoin.finrank j).symm.trans eq
  let L := (minpoly F q).SplittingField
  have hs : s ∈ F⟮q⟯ := same.symm ▸ mem_adjoin_simple_self _ _
  have sp : ((minpoly F s).map (algebraMap F L)).Splits :=
    IntermediateField.splits_of_mem_adjoin F E (by
      intro y hy
      obtain rfl : y = q := hy
      exact ⟨j,SplittingField.splits _⟩) hs
  obtain ⟨a,ha⟩ := (minpoly.irreducible i).associated_of_dvd ip dv
  have sp' : (p.map (algebraMap F L)).Splits := by
    rw [← ha,Polynomial.map_mul]
    exact sp.mul (Splits.of_natDegree_eq_zero (by rw [natDegree_map,natDegree_eq_zero_of_isUnit a.isUnit]))
  let g := SplittingField.lift p sp'
  have lower : 5040 ≤ finrank F L :=
    b.trans (LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.injective)
  obtain ⟨⟨iso⟩,_⟩ := maximal _ deg.le lower
  refine ⟨same,deg,⟨iso⟩,fun rad => ?_⟩
  have := isSolvable_gal_of_irreducible rad (minpoly.irreducible j) (minpoly.aeval F q)
  exact Equiv.Perm.not_isSolvable (Fin 7) (by simp; exact_mod_cast (by decide : 5 ≤ 7))
    (Group.isSolvable_of_surjective (f := iso.toMonoidHom) iso.surjective)
end
end GenericSeven
