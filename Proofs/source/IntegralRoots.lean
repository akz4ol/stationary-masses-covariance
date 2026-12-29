import Minimal
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic
open Polynomial NumberField
open scoped NumberField
namespace PhyLean.Reversible.InteriorExample
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev target := minpoly ℚ chain.negativePart
theorem irr : Irreducible target := minpoly.irreducible algebraic.isIntegral
def multiplier (E : Type) [Field E] : E :=
  3679232860046905305667120751567143237118689870325007463981423385606119600
variable {E : Type} [Field E] [NumberField E]
theorem scaled_eval (x : target.rootSet E) :
    aeval (multiplier E * x.val) scaled = 0 := by
  have h := (mem_rootSet.mp x.property).2
  have aux (z : E) (hz : aeval z target = 0) : aeval z rationalP = 0 := by
    unfold target at hz
    rw [exact_minpoly,map_mul,aeval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_right
      ((map_ne_zero_iff _ (algebraMap ℚ E).injective).mpr
        (inv_ne_zero (leadingCoeff_ne_zero.mpr rationalP_irreducible.ne_zero)))
  have h' := aux _ h
  unfold rationalP at h'
  unfold multiplier scaled
  simp only [map_add,map_mul,map_pow,map_ofNat,map_one,map_neg,aeval_X] at h' ⊢
  linear_combination (3679232860046905305667120751567143237118689870325007463981423385606119600:E)^6*h'

def integralRoot (x : target.rootSet E) : 𝓞 E :=
  ⟨multiplier E * x.val, scaled, scaled_monic, scaled_eval x⟩

theorem intProduct (hc : Fintype.card (target.rootSet E) = 7) :
    scaled.map (algebraMap ℤ (𝓞 E)) = ∏ i : target.rootSet E, (X - C (integralRoot i)) := by
  classical
  apply Polynomial.map_injective (algebraMap (𝓞 E) E) (IsFractionRing.injective _ _)
  rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq,Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (scaled_monic.map _) ?_ ?_
  · apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      apply isCoprime_X_sub_C_of_isUnit_sub
      apply IsUnit.mk0
      apply sub_ne_zero.mpr
      change multiplier E * i.val ≠ multiplier E * j.val
      exact fun h => hij (Subtype.ext (mul_left_cancel₀ (by unfold multiplier; norm_num) h))
    · intro i
      rw [dvd_iff_isRoot,IsRoot.def,eval_map]
      exact scaled_eval i
  · rw [scaled_monic.natDegree_map,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,hc]
    unfold scaled
    compute_degree!

end
end PhyLean.Reversible.InteriorExample
