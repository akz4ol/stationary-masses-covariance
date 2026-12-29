import RectEval
open Polynomial Finset
namespace HeightDet
noncomputable section
variable {a b : ℕ}
theorem rationalFormula : rationalize = Polynomial.mapRingHom
    (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
  apply bindUnique
  · rw [rationalize,bindX]; simp
  · rw [rationalize,bindY]; simp

theorem boxNe {w : Rect a b → ℤ} (h : w ≠ 0) : rationalize (boxPoly w) ≠ 0 := by
  rw [rationalFormula]
  change ((boxPoly w).map (Polynomial.mapRingHom (Int.castRingHom ℚ))) ≠ 0
  intro e
  apply h
  funext i
  change w i = 0
  have z := congrArg (fun F : Q2 => (F.coeff i.1.val).coeff i.2.val) e
  simpa only [coeff_map,Polynomial.coe_mapRingHom,boxCoeff,coeff_zero,Int.coe_castRingHom,
    Int.cast_eq_zero] using z

theorem boxDeg (w : Rect a b → ℤ) : (boxPoly w).natDegree ≤ b := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.1.isLt))

theorem boxY (w : Rect a b → ℤ) : (rationalize (boxPoly w)).natDegree ≤ b := by
  rw [rationalFormula]
  exact natDegree_map_le.trans (boxDeg w)

theorem boxX (w : Rect a b → ℤ) : (exchange (rationalize (boxPoly w))).natDegree ≤ a := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  rw [exchangeCoeff,rationalFormula,coeff_zero]
  change (((boxPoly w).map (Polynomial.mapRingHom (Int.castRingHom ℚ))).coeff j).coeff i = 0
  rw [coeff_map,Polynomial.coe_mapRingHom,coeff_map]
  have t : ((boxPoly w).coeff j).natDegree ≤ a := by
    rw [boxPoly,finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro k _
    rw [coeff_C_mul_X_pow]
    split
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
        (Nat.le_of_lt_succ k.2.isLt))
    · simp
  rw [coeff_eq_zero_of_natDegree_lt (t.trans_lt hi),map_zero]
end
end HeightDet
