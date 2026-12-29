import Bounds
open Polynomial Matrix Finset IntermediateField
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n)

/-- Remove the known stochastic eigenvalue before bounding the degree. -/
theorem nontrivial_tangent_degree (r : C.RationalJoint) {z : ℝ} (h : z ∈ C.tangentRoots)
    (e1 : z ≠ 1) : DegreeAtMost (n-1) z := by
  obtain ⟨x,pos,_,e⟩ := h
  choose w hw using fun i j => IntermediateField.mem_bot.mp (C.rat_transition r i j)
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of w
  have eq : M.map (algebraMap ℚ ℝ) = C.P := by ext i j; exact hw i j
  have ev : aeval z M.charpoly = 0 := by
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
  have root : IsRoot M.charpoly 1 := by
    apply (algebraMap ℚ ℝ).injective
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval,map_one,map_zero,
      aeval_def,← eval_map,← Matrix.charpoly_map,eq,eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨fun _ => 1,?_,?_⟩
    · intro h
      exact one_ne_zero (congrFun h ⟨0,C.size⟩)
    rw [sub_mulVec,sub_eq_zero]
    funext i
    rw [scalar_apply,mulVec_diagonal,one_mul]
    simp [mulVec,dotProduct,C.stochastic]
  obtain ⟨q,b⟩ := Polynomial.dvd_iff_isRoot.mpr root
  have t := M.charpoly_monic.ne_zero
  have k : q ≠ 0 := fun a => t (by rw [b,a,mul_zero])
  rw [b,map_mul,map_sub,aeval_X,aeval_C,map_one] at ev
  refine bound_of_poly ((mul_eq_zero.mp ev).resolve_left (sub_ne_zero.mpr e1)) k ?_
  have a : M.charpoly.natDegree = n := by simp
  rw [b,natDegree_mul (X_sub_C_ne_zero _) k,natDegree_X_sub_C] at a
  omega
#print axioms nontrivial_tangent_degree
end
end PhyLean.Reversible
