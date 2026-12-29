import TraceGeneric
import Stable
open Polynomial Finset
namespace TraceSeven
noncomputable section
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {p g : F[X]}
set_option maxHeartbeats 1800000

theorem fromFactor (d : p.natDegree = 7) (sep : p.Separable) (dv : g ∣ p) :
    ∃ a : F, (normalized g.natDegree p).eval a = 0 := by
  let E := p.SplittingField
  have : Normal F E := Normal.of_isSplittingField p
  have : IsGalois F E := {}
  obtain ⟨t,card,inside,stable⟩ := HalfMass.stableSet sep dv
  obtain ⟨e⟩ := enumExists d sep
  let b : ↥t → Seven := fun x => e ⟨x.val,inside x.val x.property⟩
  have inj : Function.Injective b := by
    intro x y h
    exact Subtype.ext (congrArg (fun u : p.rootSet E => u.val) (e.injective h))
  let s := univ.image b
  have ds : s.card = g.natDegree := by
    rw [show s = univ.image b from rfl,card_image_of_injective _ inj,card_univ,
      Fintype.card_coe,card]
  have w : value (label e) s = ∑ x ∈ t, -(algebraMap F E p.leadingCoeff * x) := by
    rw [value,show s = univ.image b from rfl,sum_image inj.injOn]
    simp only [label,b,e.symm_apply_apply]
    exact sum_attach t (fun x => -(algebraMap F E p.leadingCoeff * x))
  have fixed : value (label e) s ∈ (⊥ : IntermediateField F E) := by
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro σ
    have same : t.image σ = t := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact stable σ y hy
      · rw [card_image_of_injective _ σ.injective]
    rw [w,map_sum]
    have hc : σ (algebraMap F E p.leadingCoeff) = algebraMap F E p.leadingCoeff := σ.commutes _
    simp only [map_neg,map_mul,hc]
    exact (sum_image (f := fun x => -(algebraMap F E p.leadingCoeff * x))
      (s := t) σ.injective.injOn).symm.trans (by rw [same])
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp fixed
  refine ⟨a,?_⟩
  apply (algebraMap F E).injective
  rw [← eval_map_apply,map_zero,ha,normalized,eqMap]
  exact isRootEq (labelProd d e) s ds
#print axioms fromFactor
end
end TraceSeven
