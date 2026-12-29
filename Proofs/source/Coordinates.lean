import Optimizer
import Mathlib.FieldTheory.AlgebraicClosure
open Matrix Finset
namespace PhyLean.Reversible.InteriorExample
noncomputable section
set_option maxHeartbeats 2000000

private abbrev K := algebraicClosure ℚ ℝ
private theorem slope_mem : slope chain.negativePart ∈ K := by
  have z : chain.negativePart ∈ K := mem_algebraicClosure_iff.mpr algebraic
  unfold slope
  repeat' first | exact z | exact pow_mem z _ | exact one_mem _ | exact ofNat_mem _ _ | apply add_mem | apply div_mem |
    apply neg_mem | apply mul_mem

private theorem mass_mem (i : Fin 3) : chain.π i ∈ K := by
  fin_cases i
  all_goals exact div_mem (ofNat_mem _ _) (ofNat_mem _ _)

private theorem dir_mem (i : Fin 3) : chain.direction 1 (slope chain.negativePart) i ∈ K := by
  fin_cases i
  · exact one_mem _
  · exact slope_mem
  · exact div_mem (neg_mem (add_mem (mul_mem (mass_mem 0) (one_mem _))
      (mul_mem (mass_mem 1) slope_mem))) (mass_mem 2)

theorem algebraic_coordinates (i : Fin 3) :
    IsAlgebraic ℚ (winner chain.negativePart i) := by
  apply mem_algebraicClosure_iff.mp
  let d := chain.direction 1 (slope chain.negativePart)
  have v : chain.second d ∈ K := by
    unfold second mean
    exact sum_mem fun j _ => mul_mem (mass_mem j) (pow_mem (dir_mem j) 2)
  have u : chain.third d ∈ K := by
    unfold third mean
    exact sum_mem fun j _ => mul_mem (mass_mem j) (pow_mem (dir_mem j) 3)
  have w : pairTerms d ∈ K := add_mem (add_mem (mul_mem (dir_mem 0) (dir_mem 1))
    (mul_mem (dir_mem 0) (dir_mem 2))) (mul_mem (dir_mem 1) (dir_mem 2))
  have h := mul_mem v (add_mem v w)
  exact div_mem h (sub_mem h (mul_mem u (dir_mem i)))

/-- All positive minimizers with positive loss lie on a single ray. -/
theorem unique_ray {f : Fin 3 → ℝ} (p : ∀ i, 0 < f i) (l : 0 < chain.loss f)
    (e : chain.cov f = chain.negativePart*chain.loss f) :
    ∀ i, f i = chain.harmonic f*winner chain.negativePart i := by
  let r := (Real.sqrt (chain.loss f))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have k : r^2*chain.loss f = 1 := by
    unfold r; rw [inv_pow,Real.sq_sqrt l.le,inv_mul_cancel₀ l.ne']
  let y := fun i => r*f i
  have u (i) : 0 < y i := mul_pos hr (p i)
  have m : chain.mean y = r*chain.mean f := by
    simp only [mean,y,mul_left_comm (chain.π _) r,← Finset.mul_sum]
  have h : chain.harmonic y = r*chain.harmonic f := by
    have a : r*chain.reciprocal y = chain.reciprocal f := by
      rw [reciprocal,reciprocal,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      have j := p i
      unfold y
      field_simp
    rw [harmonic,harmonic,← a]
    have j := chain.reciprocal_pos u
    field_simp
  have v : chain.moment y = r^2*chain.moment f := by
    change (r • f) ⬝ᵥ (chain.H *ᵥ (r • f)) = _
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,moment]
    ring
  have ly : chain.loss y = 1 := by
    rw [loss,m,h]
    rw [loss] at k
    linarith only [k]
  have cy : chain.cov y = chain.negativePart := by
    rw [cov,m,v]
    rw [cov] at e
    linear_combination r^2*e + chain.negativePart*k
  intro i
  have a := normalized_rigidity u ly cy i
  rw [h,mul_assoc] at a
  exact mul_left_cancel₀ hr.ne' a
#print axioms algebraic_coordinates
#print axioms unique_ray
end
end PhyLean.Reversible.InteriorExample
