import Maximal
open Polynomial Module
namespace Geometric
noncomputable section
set_option maxHeartbeats 2000000

theorem five {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] (p : F[X])
    (ip : Irreducible p) (d : p.natDegree = 7)
    (ns : ¬(p.map (algebraMap F L)).Splits)
    {ι : Type} [Fintype ι] (c : Fintype.card ι = 5) (r : ι → L)
    (inj : Function.Injective r) (hr : ∀ i, aeval (r i) p = 0) :
    5040 ≤ finrank F p.SplittingField := by
  classical
  let q := p.map (algebraMap F L)
  let E := q.SplittingField
  have : IsGalois L E := IsGalois.of_separable_splitting_field
    ((separable_map (algebraMap F L)).mpr ip.separable)
  have sp : (p.map (algebraMap F E)).Splits := by
    rw [IsScalarTower.algebraMap_eq F L E,← Polynomial.map_map]
    exact SplittingField.splits q
  have : Fact (p.map (algebraMap F E)).Splits := ⟨sp⟩
  let U := p.rootSet E
  have count : Fintype.card U = 7 := (card_rootSet_eq_natDegree ip.separable sp).trans d
  have moved : ∃ (x : U) (σ : Gal(E/L)), σ x.val ≠ x.val := by
    by_contra! h
    apply ns
    apply Splits.of_splits_map (algebraMap L E) (SplittingField.splits q)
    intro a ha
    apply (IsGalois.mem_range_algebraMap_iff_fixed a).mpr
    have he : a ∈ U := by
      unfold q at ha
      rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq] at ha
      refine mem_rootSet.mpr ⟨ip.ne_zero,?_⟩
      rw [aeval_def,← eval_map]
      exact (mem_roots (Polynomial.map_ne_zero ip.ne_zero)).mp ha
    exact h ⟨a,he⟩
  obtain ⟨x,σ,hx⟩ := moved
  let τ := σ.restrictScalars F
  let j := Gal.galActionHom p E
  let g := Gal.restrict p E τ
  let w := j g
  have act (z : U) : (w z).val = σ z.val := Gal.galActionHom_restrict p E τ z
  have ne : w ≠ 1 := fun h => hx (by rw [← act,h]; rfl)
  let f : ι → U := fun i => ⟨algebraMap L E (r i),mem_rootSet.mpr ⟨ip.ne_zero,by
    change aeval ((IsScalarTower.toAlgHom F L E) (r i)) p = 0
    rw [aeval_algHom_apply,hr,map_zero]⟩⟩
  have hf : Function.Injective f := fun i k h =>
    inj ((algebraMap L E).injective (congrArg Subtype.val h))
  have fix (i) : w (f i) = f i := Subtype.ext ((act _).trans (σ.commutes _))
  have sw : w.IsSwap := by
    apply Equiv.Perm.card_support_eq_two.mp
    have le : Finset.univ.image f ⊆ w.supportᶜ := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      simp [fix]
    have h := Finset.card_le_card le
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,c,Finset.card_compl,count] at h
    have := Equiv.Perm.two_le_card_support_of_ne_one ne
    omega
  have ji := Gal.galActionHom_injective p E
  have sur : Function.Surjective j := by
    apply MonoidHom.range_eq_top.mp
    refine Equiv.Perm.subgroup_eq_top_of_swap_mem ?_ ?_ ⟨g,rfl⟩ sw
    · rw [count]; decide
    · rw [count,Fintype.card_eq_nat_card,Nat.card_congr (MonoidHom.ofInjective ji).toEquiv.symm]
      simpa only [d] using Gal.prime_degree_dvd_card ip (by rw [d]; decide)
  rw [← Gal.card_of_separable ip.separable,Nat.card_congr (Equiv.ofBijective j ⟨ji,sur⟩),
    Nat.card_eq_fintype_card,Fintype.card_perm,count]
  decide
end
end Geometric
