import Specialize
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.GroupTheory.Perm.Cycle.Type
open Polynomial Module
namespace GenericSeven
noncomputable section
variable {F : Type} [Field F] [CharZero F]
local instance split (p : F[X]) : Fact (p.map (algebraMap F p.SplittingField)).Splits :=
  ⟨SplittingField.splits p⟩

theorem maximal (p : F[X]) (d : p.natDegree ≤ 7)
    (b : 5040 ≤ finrank F p.SplittingField) :
    Nonempty (p.Gal ≃* Equiv.Perm (Fin 7)) ∧
    Function.Bijective (Gal.galActionHom p p.SplittingField) ∧
    Fintype.card (p.rootSet p.SplittingField) = 7 := by
  classical
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := { }
  let T := p.rootSet p.SplittingField
  let j := Gal.galActionHom p p.SplittingField
  have inj := Gal.galActionHom_injective p p.SplittingField
  have n : Fintype.card T ≤ 7 := by
    simpa [Set.fintypeCard_eq_ncard,T] using (ncard_rootSet_le p p.SplittingField).trans d
  have h : 5040 ≤ Fintype.card p.Gal := by
    rw [Fintype.card_eq_nat_card]
    exact b.trans_eq (IsGalois.card_aut_eq_finrank F p.SplittingField).symm
  have u : Fintype.card p.Gal ≤ Fintype.card (Equiv.Perm T) := Fintype.card_le_of_injective j inj
  have c : Fintype.card T = 7 := by
    rw [Fintype.card_perm] at u
    by_contra he
    have w := (h.trans u).trans (Nat.factorial_le (show Fintype.card T ≤ 6 by omega))
    exact (by decide : ¬ 5040 ≤ Nat.factorial 6) w
  have bj : Function.Bijective j := (Fintype.bijective_iff_injective_and_card j).mpr
    ⟨inj,le_antisymm u (by rw [Fintype.card_perm,c]; exact h)⟩
  exact ⟨⟨(MulEquiv.ofBijective j bj).trans (Equiv.permCongrHom (Fintype.equivFinOfCardEq c))⟩,bj,c⟩

theorem irreducible (p : F[X]) (d : p.natDegree ≤ 7)
    (b : 5040 ≤ finrank F p.SplittingField) : Irreducible p := by
  classical
  obtain ⟨_,bj,c⟩ := maximal p d b
  let E := p.SplittingField
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (c.symm ▸ (show 0 < 7 by decide) :
    0 < Fintype.card (p.rootSet E))
  have hx := mem_rootSet.mp x.property
  have hi : IsIntegral F x.val := Algebra.IsIntegral.isIntegral _
  have sub : p.rootSet E ⊆ (minpoly F x.val).rootSet E := by
    intro y hy
    let z : p.rootSet E := ⟨y,hy⟩
    obtain ⟨g,hg⟩ := bj.2 (Equiv.swap x z)
    obtain ⟨σ,rfl⟩ := Gal.restrict_surjective p E g
    have e : σ x.val = y := by
      rw [← Gal.galActionHom_restrict p E,hg,Equiv.swap_apply_left]
    apply mem_rootSet.mpr
    refine ⟨minpoly.ne_zero hi,?_⟩
    rw [← e,aeval_algHom_apply,minpoly.aeval,map_zero]
  have l : p.natDegree ≤ (minpoly F x.val).natDegree := by
    apply d.trans
    rw [← c,Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard sub).trans (ncard_rootSet_le _ _)
  exact (associated_of_dvd_of_natDegree_le (minpoly.dvd F _ hx.2) hx.1 l).irreducible
    (minpoly.irreducible hi)
end
end GenericSeven
