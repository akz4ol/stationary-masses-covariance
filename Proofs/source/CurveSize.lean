import ProjectCurve
open Polynomial Finset Matrix
namespace HeightDet
noncomputable section

theorem detSize {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ[X])
    {d : ℕ} (h : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ Fintype.card I * d := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have e : (∏ i, A (σ i) i).natDegree ≤ Fintype.card I * d := by
    apply (natDegree_prod_le _ _).trans
    simpa using sum_le_sum (s := (univ : Finset I)) (fun i _ => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with a|a
  · rw [a,one_smul]; exact e
  · rw [a,Units.neg_smul,one_smul,natDegree_neg]; exact e

theorem resSize (φ : Q2 →+* ℚ[X]) (P Q : Q2[X]) (d : ℕ)
    (a : ∀ i, (φ (P.coeff i)).natDegree ≤ d)
    (b : ∀ i, (φ (Q.coeff i)).natDegree ≤ d) :
    (φ (resultant P Q)).natDegree ≤ (P.natDegree+Q.natDegree)*d := by
  rw [resultant,RingHom.map_det]
  conv_rhs => rw [← Fintype.card_fin (P.natDegree+Q.natDegree)]
  apply detSize
  intro i j
  change (φ (sylvester P Q _ _ i j)).natDegree ≤ _
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [sylvester,of_apply,Fin.addCases_left]
    split
    · apply b
    · simp
  · intro k
    simp only [sylvester,of_apply,Fin.addCases_right]
    split
    · apply a
    · simp

theorem relationSize {D : ℕ} (φ : Q2 →+* ℚ[X])
    (hx : (φ (C X)).natDegree ≤ 1) (hy : (φ X).natDegree ≤ 1)
    (c : Rows D → ℚ) (k : ℕ) : (φ ((relation c).coeff k)).natDegree ≤ D := by
  rw [relation,finsetSum_coeff,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [atom,coeff_C_mul_X_pow]
  split
  · simp only [map_mul,map_pow]
    have cc : φ (C (C (c i))) = C (c i) := by
      have e : φ.comp ((C : ℚ[X] →+* Q2).comp C) = C := Subsingleton.elim _ _
      exact DFunLike.congr_fun e _
    rw [cc]
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add (natDegree_C_mul_le _ _) (natDegree_pow_le)).trans
    apply (Nat.add_le_add natDegree_pow_le le_rfl).trans
    have ij : i.2.1.val ≤ i.1.val := Nat.le_of_lt_succ i.2.1.isLt
    have x := Nat.mul_le_mul_left i.2.1.val hx
    have y := Nat.mul_le_mul_left (i.1.val - i.2.1.val) hy
    omega
  · simp
end
end HeightDet
