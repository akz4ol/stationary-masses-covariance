import InteriorDegree
import RationalEnds
import Minimal
open Matrix Finset IntermediateField
namespace PhyLean.Reversible
noncomputable section
variable (C : Reversible 3)

theorem candidate_degree (r : C.RationalJoint) (h : ¬ C.H.PosSemidef) {q : ℝ}
    (e : q ∈ C.septicRoots) : DegreeAtMost 7 q := by
  rcases e with (a|b)|⟨g,z,mg,sg,jg,lt,k⟩
  · exact (C.tangent_degree r a).mono (by decide)
  · exact (bound_of_rat (C.rational_face r b)).mono (by decide)
  rw [← k.2.2.1]
  exact C.interior_bound r h z mg sg jg lt

/-- The true sharp coefficient, including positive definite and singular cases. -/
theorem universal_degree (r : C.RationalJoint) :
    ∃ q, IsGreatest {c | C.Valid c} q ∧ DegreeAtMost 7 q := by
  by_cases p : C.H.PosDef
  · exact ⟨_,C.sharp p (by decide),(bound_of_rat (C.rational_positive r p)).mono (by decide)⟩
  by_cases s : C.H.PosSemidef
  · exact ⟨_,C.singular_sharp s p,(bound_of_rat (zero_mem BaseQ)).mono (by decide)⟩
  exact ⟨_,(C.negative_sharp s).2,C.candidate_degree r s (C.septic_formula s).1⟩

theorem rationalJoint_iff :
    C.RationalJoint ↔ (∀ i, C.π i ∈ BaseQ) ∧ (∀ i j, C.P i j ∈ BaseQ) :=
  ⟨fun r => ⟨C.rat_mass r,C.rat_transition r⟩,
    fun ⟨m,p⟩ i j => mul_mem (m i) (p i j)⟩

theorem rational_of_connected (p : ∀ i j, C.P i j ∈ BaseQ)
    (paths : ∀ i j, Relation.ReflTransGen (fun a b => 0 < C.P a b) i j) :
    C.RationalJoint := by
  have step {i j : Fin 3} (u : 0 < C.P i j) : C.π j / C.π i ∈ BaseQ := by
    have b := C.balance i j
    have v : C.P j i ≠ 0 := by
      intro e
      rw [e,mul_zero] at b
      exact (mul_pos (C.positive i) u).ne b.symm
    rw [show C.π j / C.π i = C.P i j / C.P j i by
      rw [div_eq_div_iff (C.positive i).ne' v]; linarith only [b]]
    exact div_mem (p i j) (p j i)
  have ratio (i j : Fin 3) : C.π j / C.π i ∈ BaseQ := by
    have path := paths i j
    induction path with
    | refl => rw [div_self (C.positive i).ne']; exact one_mem _
    | @tail k l _ h ih =>
      have a := C.positive k
      rw [show C.π l / C.π i = C.π l / C.π k * (C.π k / C.π i) by
        have b := C.positive i
        field_simp]
      exact mul_mem (step h) ih
  apply C.rationalJoint_iff.mpr
  refine ⟨fun i => ?_,p⟩
  have t : (∑ j, C.π j / C.π i) ∈ BaseQ := sum_mem fun j _ => ratio i j
  rw [← Finset.sum_div,C.total,one_div] at t
  simpa using inv_mem t

theorem connected_degree (p : ∀ i j, C.P i j ∈ BaseQ)
    (paths : ∀ i j, Relation.ReflTransGen (fun a b => 0 < C.P a b) i j) :
    ∃ q, IsGreatest {c | C.Valid c} q ∧ DegreeAtMost 7 q :=
  C.universal_degree (C.rational_of_connected p paths)

namespace InteriorExample
theorem rational_joint : chain.RationalJoint := by
  apply chain.rationalJoint_iff.mpr
  constructor
  · intro i
    fin_cases i <;> exact div_mem (ofNat_mem _ _) (ofNat_mem _ _)
  intro i j
  fin_cases i <;> fin_cases j <;>
    exact div_mem (by first | exact one_mem _ | exact ofNat_mem _ _) (ofNat_mem _ _)
end InteriorExample

/-- Sharp degree bound over the entire class. -/
theorem sharp_degree_bound :
    IsGreatest {n : ℕ | ∃ (D : Reversible 3) (q : ℝ), D.RationalJoint ∧
      IsGreatest {c | D.Valid c} q ∧ (minpoly ℚ q).natDegree = n} 7 := by
  refine ⟨⟨InteriorExample.chain,_,InteriorExample.rational_joint,
    (InteriorExample.chain.negative_sharp InteriorExample.indefinite).2,
    InteriorExample.minimal_degree⟩,?_⟩
  rintro n ⟨D,q,r,h,rfl⟩
  obtain ⟨z,m,d⟩ := D.universal_degree r
  rw [h.unique m]
  exact d.2

#print axioms universal_degree
#print axioms connected_degree
#print axioms sharp_degree_bound
end
end PhyLean.Reversible
