import LiftPeel
open Polynomial
namespace HeightDet.LiftWeight
noncomputable section
set_option maxHeartbeats 1600000

structure LiftData (F : Bi) (d : ℕ) : Prop where
  high : (rationalize F).natDegree ≠ 0
  size : ∀ i, ((rationalize F).coeff i).natDegree ≤ d

theorem divisorSize {F V : Q2} {d : ℕ} (nz : F ≠ 0) (a : V ∣ F)
    (b : ∀ i, (F.coeff i).natDegree ≤ d) (i : ℕ) : (V.coeff i).natDegree ≤ d := by
  have n : exchange F ≠ 0 := fun e => nz (by rw [← exchTwice F,e,map_zero])
  have j : (exchange F).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k h
    apply Polynomial.ext
    intro t
    rw [exchangeCoeff,coeff_eq_zero_of_natDegree_lt ((b t).trans_lt h),coeff_zero]
  have v := (natDegree_le_of_dvd (map_dvd exchange a) n).trans j
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k h
  rw [← exchangeCoeff,coeff_eq_zero_of_natDegree_lt (v.trans_lt h),coeff_zero]

theorem simpleDivisor {F V : Q2} {x y : ℤ} (d : V ∣ F) (a : ratPair x y V = 0)
    (p : ratPair x y F.derivative ≠ 0) : V.natDegree ≠ 0 := by
  obtain ⟨Q,rfl⟩ := d
  intro e
  have z : V.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero e,derivative_C]
  exact p (by simp [derivative_mul,z,a])

def free (F : Bi) (k : ℕ) (x y : ℤ) :=
  (line F x).derivative.eval y ≠ 0 ∧ ¬marked (rationalize F) k x y

theorem target {F : Bi} {d : ℕ} (ok : LiftData F d) (k : ℕ) :
    ∃ V : Q2, clean V k ∧ V.natDegree ≤ (rationalize F).natDegree ∧
      (∀ i, (V.coeff i).natDegree ≤ d) ∧
      ∀ x y, (line F x).eval y = 0 → free F k x y →
        V.natDegree ≠ 0 ∧ ratPair x y V = 0 := by
  have nz : rationalize F ≠ 0 := fun z => ok.high (by rw [z,natDegree_zero])
  obtain ⟨V,a,b,c⟩ := peel _ k nz
  refine ⟨V,b,natDegree_le_of_dvd a nz,divisorSize nz a ok.size,?_⟩
  rintro x y h ⟨s,t⟩
  have r : ratPair x y (rationalize F).derivative ≠ 0 := by
    rw [line,derivative_map] at s
    rw [diffRat,lineEval,line]
    exact Int.cast_ne_zero.mpr s
  have v := c x y (by rw [lineEval,h,Int.cast_zero]) r t
  exact ⟨simpleDivisor a v r,v⟩
#print axioms target
end
end HeightDet.LiftWeight
