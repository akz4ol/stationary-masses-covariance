import Coordinates
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Finite

open Polynomial Matrix Finset IntermediateField
namespace PhyLean.Reversible
noncomputable section
abbrev BaseQ := (⊥ : IntermediateField ℚ ℝ)
def DegreeAtMost (n : ℕ) (x : ℝ) :=
  IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ n

theorem bound_of_poly {p : ℚ[X]} {x : ℝ} {n : ℕ}
    (h : aeval x p = 0) (ne : p ≠ 0) (d : p.natDegree ≤ n) :
    DegreeAtMost n x :=
  ⟨⟨p,ne,h⟩,(natDegree_le_of_dvd (minpoly.dvd ℚ x h) ne).trans d⟩

theorem bound_of_rat {x : ℝ} (h : x ∈ BaseQ) : DegreeAtMost 1 x := by
  obtain ⟨r,rfl⟩ := IntermediateField.mem_bot.mp h
  exact bound_of_poly (p := X - C r) (by simp) (X_sub_C_ne_zero _) (by simp)

theorem DegreeAtMost.mono {n m : ℕ} {x : ℝ} (h : DegreeAtMost n x) (e : n ≤ m) :
    DegreeAtMost m x := ⟨h.1,h.2.trans e⟩

theorem DegreeAtMost.in_simple {n : ℕ} {x y : ℝ} (h : DegreeAtMost n x)
    (e : y ∈ ℚ⟮x⟯) : DegreeAtMost n y := by
  have i := h.1.isIntegral
  have := IntermediateField.adjoin.finiteDimensional i
  have j : IsIntegral ℚ y := IntermediateField.isIntegral_iff.mp
    (IsIntegral.of_finite ℚ (⟨y,e⟩ : ℚ⟮x⟯))
  refine ⟨j.isAlgebraic,?_⟩
  have a : ℚ⟮y⟯ ≤ ℚ⟮x⟯ := adjoin_simple_le_iff.mpr e
  have b := IntermediateField.finrank_le_of_le_right a
  rw [IntermediateField.adjoin.finrank j,IntermediateField.adjoin.finrank i] at b
  exact b.trans h.2

variable {n : ℕ} (C : Reversible n)
def RationalJoint := ∀ i j, C.H i j ∈ BaseQ

theorem rat_mass (r : C.RationalJoint) (i) : C.π i ∈ BaseQ := by
  rw [← C.row i]
  exact sum_mem fun j _ => r i j

theorem rat_transition (r : C.RationalJoint) (i j) : C.P i j ∈ BaseQ := by
  have a := div_mem (r i j) (C.rat_mass r i)
  simpa [H,mul_div_cancel_left₀ _ (C.positive i).ne'] using a

theorem tangent_degree (r : C.RationalJoint) {z : ℝ} (h : z ∈ C.tangentRoots) :
    DegreeAtMost n z := by
  obtain ⟨x,pos,_,e⟩ := h
  choose w hw using fun i j => IntermediateField.mem_bot.mp (C.rat_transition r i j)
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of w
  have eq : M.map (algebraMap ℚ ℝ) = C.P := by ext i j; exact hw i j
  apply bound_of_poly (p := M.charpoly) _ M.charpoly_monic.ne_zero
    (by simp [Matrix.charpoly_natDegree_eq_dim])
  rw [aeval_def,← eval_map,← Matrix.charpoly_map,eq,eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,?_,?_⟩
  · intro a; simp [a,second,mean] at pos
  rw [sub_mulVec,sub_eq_zero]
  funext i
  have a : C.π i*(C.P *ᵥ x) i = (C.H *ᵥ x) i := by
    simp [mulVec,dotProduct,H,Finset.mul_sum,mul_assoc]
  rw [scalar_apply,mulVec_diagonal]
  apply mul_left_cancel₀ (C.positive i).ne'
  rw [a,e]
  ring
end
end PhyLean.Reversible
