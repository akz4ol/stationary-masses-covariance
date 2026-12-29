import TraceIrred
import Mathlib.RingTheory.Polynomial.IntegralNormalization
open Polynomial Finset Module
namespace TraceSeven
noncomputable section
open scoped Classical
variable {F : Type} [Field F] {p : F[X]}
set_option maxHeartbeats 1600000

def normalized (k : ℕ) (p : F[X]) := equation k p.integralNormalization

abbrev enum (p : F[X]) := p.rootSet p.SplittingField ≃ Seven

theorem enumExists (d : p.natDegree = 7) (sep : p.Separable) : Nonempty (enum p) :=
  ⟨Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree sep (SplittingField.splits p)).trans d)⟩

def label (e : enum p) (i : Seven) :=
  -(algebraMap F p.SplittingField p.leadingCoeff * (e.symm i).val)

theorem labelInj (d : p.natDegree = 7) (e : enum p) : Function.Injective (label e) := by
  have nz : p ≠ 0 := by intro h; simp [h] at d
  have a := (_root_.map_ne_zero (algebraMap F p.SplittingField)).mpr
    (leadingCoeff_ne_zero.mpr nz)
  exact fun _ _ h => e.symm.injective (Subtype.ext (mul_left_cancel₀ a (neg_injective h)))

theorem labelProd (d : p.natDegree = 7) (e : enum p) :
    p.integralNormalization.map (algebraMap F p.SplittingField) =
      ∏ i, (X + C (label e i)) := by
  have nz : p ≠ 0 := by intro h; simp [h] at d
  have m := monic_integralNormalization nz
  simp only [label,map_neg,← sub_eq_add_neg]
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (m.map _) ?_ ?_
  · apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _
        (sub_ne_zero.mpr (fun eq => hij (labelInj d e (congrArg Neg.neg eq)))))
    · intro i
      rw [dvd_iff_isRoot,IsRoot.def,eval_map]
      exact integralNormalization_aeval_eq_zero (mem_rootSet.mp (e.symm i).property).2
        (fun _ h => (map_eq_zero_iff _ (algebraMap F p.SplittingField).injective).mp h)
  · rw [m.natDegree_map,natDegree_integralNormalization,natDegree_finsetProd_X_sub_C_eq_card,
      card_univ,Fintype.card_fin,d]

local instance sp (p : F[X]) : Fact ((p.map (algebraMap F p.SplittingField)).Splits) :=
  ⟨SplittingField.splits _⟩

theorem normalizedIrred [CharZero F] (d : p.natDegree = 7)
    (big : 5040 ≤ finrank F p.SplittingField) {k : ℕ} (small : k ≤ 3) :
    Irreducible (normalized k p) := by
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  obtain ⟨e⟩ := enumExists d (GenericSeven.irreducible p d.le big).separable
  refine traceIrred ⟨labelInj d e,?_⟩ (labelProd d e) small
  intro g
  obtain ⟨γ,hγ⟩ := (GenericSeven.maximal p d.le big).2.1.2 (e.trans (g.trans e.symm))
  obtain ⟨σ,rfl⟩ := Gal.restrict_surjective p p.SplittingField γ
  refine ⟨σ,fun i => ?_⟩
  have m := Gal.galActionHom_restrict p p.SplittingField σ (e.symm i)
  rw [hγ,Equiv.trans_apply,Equiv.trans_apply,e.apply_symm_apply] at m
  rw [label,label,map_neg,map_mul,σ.commutes,← m]
#print axioms normalizedIrred
end
end TraceSeven
