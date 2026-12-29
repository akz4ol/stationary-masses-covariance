import AxisCover
open Polynomial Finset
namespace HeightDet
noncomputable section
abbrev Rect (a b : ℕ) := Fin (b+1) × Fin (a+1)
variable {a b : ℕ}
def rowAt (x y : ℤ) (i : Rect a b) := x^i.2.val * y^i.1.val
def readRect (F : Q2) (i : Rect a b) := (F.coeff i.1.val).coeff i.2.val
def boxPoly (w : Rect a b → ℤ) : Bi :=
  ∑ i, C (C (w i)*X^i.2.val)*X^i.1.val

theorem readNonzero {F : Q2} (nz : F ≠ 0) (ha : (exchange F).natDegree ≤ a)
    (hb : F.natDegree ≤ b) : (readRect F : Rect a b → ℚ) ≠ 0 := by
  intro e
  apply nz
  ext j i
  simp only [coeff_zero]
  by_cases hj : b < j
  · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt hj),coeff_zero]
  by_cases hi : a < i
  · rw [← exchangeCoeff,coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi),coeff_zero]
  exact congrFun e (⟨j,by omega⟩,⟨i,by omega⟩)

theorem readEval {F : Q2} (ha : (exchange F).natDegree ≤ a)
    (hb : F.natDegree ≤ b) (x y : ℤ) :
    (∑ i : Rect a b, (rowAt x y i : ℚ)*readRect F i) = ratPair x y F := by
  rw [Fintype.sum_prod_type,ratPair,coe_eval₂RingHom,
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hb),← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have d : (F.coeff j.val).natDegree ≤ a := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [← exchangeCoeff,coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi),coeff_zero]
  change _ = eval₂ (RingHom.id ℚ) (x:ℚ) (F.coeff j.val) * (y:ℚ)^j.val
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le d),← Fin.sum_univ_eq_sum_range,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [rowAt,readRect,Int.cast_mul,Int.cast_pow,RingHom.id_apply]
  ring

theorem boxCoeff (w : Rect a b → ℤ) (i : Rect a b) :
    ((boxPoly w).coeff i.1.val).coeff i.2.val = w i := by
  rw [boxPoly,finsetSum_coeff,finsetSum_coeff,sum_eq_single i]
  · simp only [coeff_C_mul_X_pow,if_true]
  · intro j _ ne
    rw [coeff_C_mul_X_pow]
    split
    · next h =>
      rw [coeff_C_mul_X_pow,if_neg (fun e => ne (Prod.ext (Fin.ext h) (Fin.ext e)).symm)]
    · simp
  · simp

theorem boxEval (w : Rect a b → ℤ) (x y : ℤ) :
    atPair x y (boxPoly w) = ∑ i, rowAt x y i * w i := by
  rw [boxPoly,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [rowAt,atPair,coe_eval₂RingHom,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,
    coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
  ring
end
end HeightDet
