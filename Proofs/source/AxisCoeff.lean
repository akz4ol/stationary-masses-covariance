import AxisDegree
open Polynomial
namespace HeightDet
noncomputable section
theorem exchangeC (f : ℚ[X]) : exchange (C f) = f.map C := by
  have w : exchange.comp C = Polynomial.mapRingHom C := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp [exchX]
  exact DFunLike.congr_fun w f

theorem exchangeCoeff (F : Q2) (i j : ℕ) :
    ((exchange F).coeff j).coeff i = (F.coeff i).coeff j := by
  induction F using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hr]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,exchangeC,map_pow,exchY,← map_pow,
      coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

structure Axes (F : Q2) (d : ℕ) : Prop where
  fst : (exchange F).natDegree ≤ d
  snd : F.natDegree ≤ d

theorem LineBound.axes {F : Q2} {d : ℕ} (h : LineBound F d) : Axes F d :=
  ⟨h.exch.height,h.height⟩

theorem Axes.size {F : Q2} {d : ℕ} (h : Axes F d) (i : ℕ) :
    (F.coeff i).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← exchangeCoeff,coeff_eq_zero_of_natDegree_lt (h.fst.trans_lt hj),coeff_zero]

theorem Axes.divisor {F G : Q2} {d : ℕ} (h : Axes F d) (nz : F ≠ 0) (dvd : G ∣ F) :
    Axes G d := by
  have w : exchange F ≠ 0 := fun e => nz (by rw [← exchTwice F,e,map_zero])
  exact ⟨(natDegree_le_of_dvd (map_dvd exchange dvd) w).trans h.fst,
    (natDegree_le_of_dvd dvd nz).trans h.snd⟩
end
end HeightDet
