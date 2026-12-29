import PlaneCost
import CurveSize
open Polynomial Finset
namespace HeightDet
noncomputable section

def aux2 (c : Test → ℚ) : Q2 :=
  ∑ i, C (C (c i) * X^i.1.val) * X^i.2.val

theorem coeffAux2 (c : Test → ℚ) (i : Test) :
    ((aux2 c).coeff i.2.val).coeff i.1.val = c i := by
  rw [aux2,finsetSum_coeff,finsetSum_coeff,sum_eq_single i]
  · simp only [coeff_C_mul_X_pow,if_true]
  · intro j _ ne
    rw [coeff_C_mul_X_pow]
    split
    · next e =>
        rw [coeff_C_mul_X_pow,if_neg (fun h => ne (Prod.ext (Fin.ext h) (Fin.ext e)).symm)]
    · simp
  · simp

theorem aux2ne {c : Test → ℚ} (hc : c ≠ 0) : aux2 c ≠ 0 := by
  intro e
  apply hc
  funext i
  rw [← coeffAux2 c i,e]
  simp

theorem aux2deg (c : Test → ℚ) : (aux2 c).natDegree ≤ 2 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
    (Nat.le_of_lt_succ i.2.isLt))

theorem aux2size (c : Test → ℚ) (k : ℕ) : ((aux2 c).coeff k).natDegree ≤ 23 := by
  rw [aux2,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [coeff_C_mul_X_pow]
  split
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
      (Nat.le_of_lt_succ i.1.isLt))
  · simp

theorem aux2eval (c : Test → ℚ) (x y : ℤ) :
    ratPair x y (aux2 c) = ∑ i, c i * (entry x y i : ℚ) := by
  rw [aux2,map_sum]
  apply sum_congr rfl
  intro i _
  have a (q : ℚ[X]) : ratPair x y (C q) = q.eval (x:ℚ) := eval₂_C _ _
  have b : ratPair x y X = (y:ℚ) := eval₂_X _ _
  rw [map_mul,a,map_pow,b,eval_mul,eval_C,eval_pow,eval_X,entry]
  push_cast
  ring

abbrev inc := algebraMap ℚ[X] (FractionRing ℚ[X])

theorem coprimeCut {F G : Q2} (irr : Irreducible (F.map inc))
    (d : G.natDegree < F.natDegree) (ng : G ≠ 0) : resultant F G ≠ 0 := by
  have inj : Function.Injective inc := IsFractionRing.injective _ _
  have m (q : Q2) : (q.map inc).natDegree = q.natDegree := by
    by_cases z : q = 0
    · simp [z]
    exact natDegree_map_of_leadingCoeff_ne_zero inc
      ((map_ne_zero_iff _ inj).mpr (leadingCoeff_ne_zero.mpr z))
  intro e
  have r := congrArg inc e
  rw [← resultant_map_map,map_zero,← m F,← m G] at r
  have dv := irr.dvd_iff_not_isCoprime.mpr (resultant_eq_zero_iff.mp r).2
  have h := natDegree_le_of_dvd dv ((Polynomial.map_ne_zero_iff inj).mpr ng)
  rw [m,m] at h
  exact d.not_ge h
theorem ySize (P Q : Q2) (d : ℕ)
    (a : ∀ i, (P.coeff i).natDegree ≤ d)
    (b : ∀ i, (Q.coeff i).natDegree ≤ d) :
    (resultant P Q).natDegree ≤ (P.natDegree+Q.natDegree)*d := by
  rw [resultant]
  conv_rhs => rw [← Fintype.card_fin (P.natDegree+Q.natDegree)]
  apply detSize
  intro i j
  change (sylvester P Q _ _ i j).natDegree ≤ _
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · apply b
    · simp
  · intro k
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    split
    · apply a
    · simp


theorem resultantRoot {F G : Q2} (d : F.natDegree ≠ 0)
    {x y : ℤ} (a : ratPair x y F = 0) (b : ratPair x y G = 0) :
    (resultant F G).eval (x:ℚ) = 0 := by
  obtain ⟨u,v,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (.inl d)
  have t := congrArg (ratPair x y) e
  rw [map_add,map_mul,map_mul,a,b,zero_mul,zero_mul,add_zero] at t
  exact (show ratPair x y (C (resultant F G)) = (resultant F G).eval (x:ℚ) from
    eval₂_C _ _).symm.trans t.symm
end
end HeightDet
