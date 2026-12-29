import IntegralRoots
import Lift
import Swap
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.GroupTheory.Perm.Cycle.Type
open Polynomial NumberField
open scoped NumberField
namespace PhyLean.Reversible.InteriorExample
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private theorem galoisAux {F : Type} [Field F] {p : F[X]} (hp : p.Separable) :
    IsGalois F p.SplittingField := by
  have : IsSplittingField F p.SplittingField p := Polynomial.IsSplittingField.splittingField p
  exact IsGalois.of_separable_splitting_field hp

abbrev SF := target.SplittingField
local instance splitTarget : Fact (target.map (algebraMap ℚ SF)).Splits :=
  ⟨SplittingField.splits target⟩
theorem seven : Fintype.card (target.rootSet SF) = 7 :=
  (card_rootSet_eq_natDegree irr.separable (SplittingField.splits target)).trans minimal_degree

open scoped Classical in
theorem hasSwap : ∃ τ : target.Gal, (Gal.galActionHom target SF τ).IsSwap := by
  classical
  have : NumberField SF := NumberField.of_module_finite ℚ SF
  have : IsGalois ℚ SF := galoisAux irr.separable
  obtain ⟨Q,hQ,σ,hchar,hf⟩ := SepticLift.lift SF 1277
  let _ := Ideal.Quotient.field Q
  let y : target.rootSet SF → 𝓞 SF ⧸ Q := fun i => Ideal.Quotient.mk Q (integralRoot i)
  refine ⟨Gal.restrict target SF σ,swap_of_pattern seven y _ ?_ ?_⟩
  · have e := congrArg (Polynomial.map (Ideal.Quotient.mk Q)) (intProduct seven)
    rw [Polynomial.map_map,reduction,Polynomial.map_prod] at e
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at e
    exact e.symm
  · intro i
    unfold y
    rw [← hf]
    apply congrArg
    apply Subtype.ext
    change multiplier SF * (Gal.galActionHom target SF (Gal.restrict target SF σ) i).val =
      σ (multiplier SF * i.val)
    rw [Gal.galActionHom_restrict,map_mul]
    simp only [multiplier,map_ofNat]

theorem fullAction : Function.Bijective (Gal.galActionHom target SF) := by
  classical
  obtain ⟨τ,hs⟩ := hasSwap
  have inj := Gal.galActionHom_injective target SF
  refine ⟨inj,MonoidHom.range_eq_top.mp ?_⟩
  refine Equiv.Perm.subgroup_eq_top_of_swap_mem ?_ ?_ ⟨τ,rfl⟩ hs
  · rw [seven]; decide
  · rw [seven,Fintype.card_eq_nat_card,Nat.card_congr (MonoidHom.ofInjective inj).toEquiv.symm]
    have hd : target.natDegree = 7 := minimal_degree
    simpa only [hd] using Gal.prime_degree_dvd_card irr (by rw [hd]; decide)

def symmetricSeven : target.Gal ≃* Equiv.Perm (Fin 7) :=
  (MulEquiv.ofBijective _ fullAction).trans (Equiv.permCongrHom (Fintype.equivFinOfCardEq seven))

theorem order5040 : Nat.card target.Gal = 5040 := by
  rw [Nat.card_congr symmetricSeven.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm,
    Fintype.card_fin]
  decide

theorem notSolvable : ¬ Group.IsSolvable target.Gal := by
  intro h
  apply Equiv.Perm.not_isSolvable (Fin 7) (by simp; exact_mod_cast (by decide : 5 ≤ 7))
  exact Group.isSolvable_of_surjective (f := symmetricSeven.toMonoidHom) symmetricSeven.surjective

theorem noRadicalRoot {F : Type*} [Field F] [Algebra ℚ F] {z : F}
    (hz : aeval z target = 0) : z ∉ solvableByRad ℚ F :=
  fun h => notSolvable (isSolvable_gal_of_irreducible h irr hz)

theorem noRealRadicals : chain.negativePart ∉ solvableByRad ℚ ℝ :=
  noRadicalRoot (minpoly.aeval ℚ _)

theorem noComplexRadicals : (chain.negativePart : ℂ) ∉ solvableByRad ℚ ℂ := by
  apply noRadicalRoot
  change aeval ((IsScalarTower.toAlgHom ℚ ℝ ℂ) chain.negativePart) target = 0
  rw [aeval_algHom_apply,show aeval chain.negativePart target = 0 from minpoly.aeval ℚ _,map_zero]
#print axioms symmetricSeven
#print axioms noComplexRadicals
end
end PhyLean.Reversible.InteriorExample
