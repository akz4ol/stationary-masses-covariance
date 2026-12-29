import PathCount
import ArcTotal
open Polynomial Finset NormCount
namespace HeightDet
noncomputable section
set_option maxHeartbeats 1800000
theorem Axes.quadBound {d : ℕ} {F : Q2} (h : Axes F d) (φ : Q2 →+* ℚ[X])
    (x : (φ (C X)).natDegree ≤ 2) (y : (φ X).natDegree ≤ 2) :
    (φ F).natDegree ≤ 2*d+2*d := by
  have l (i : ℕ) : (φ (C (F.coeff i))).natDegree ≤ 2*d := by
    rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (h.size i)),map_sum,map_sum]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [map_mul,map_pow,map_mul,map_pow]
    rw [show φ (C (C ((F.coeff i).coeff j))) = C ((F.coeff i).coeff j) from scalarMap φ C _]
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_pow_le.trans
    have t := mem_range.mp hj
    nlinarith
  conv_lhs => rw [as_sum_range_C_mul_X_pow' F (Nat.lt_succ_of_le h.snd),map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [map_mul,map_pow]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add (l i)
  apply natDegree_pow_le.trans
  have t := mem_range.mp hi
  nlinarith


namespace LiftWeight
def coord (x a b : ℤ) : ℤ[X] := C x+C a*X^2+C b*X
def restrictP (P : Bi[X]) (w : Arc) : Bi :=
  P.map (bindXY (coord w.x w.a w.b) (coord w.y w.c w.d))

theorem restrictEval (P : Bi[X]) (w : Arc) (j : ℤ) :
    line (restrictP P w) j = fiber P (w.atZ j).1 (w.atZ j).2 := by
  rw [line,restrictP,Polynomial.map_map,fiber]
  congr 1
  apply bindUnique <;> simp [bindX,bindY,coord,atPair,Arc.atZ]

def toQ := Polynomial.mapRingHom (Int.castRingHom ℚ)
theorem coordDeg (x a b : ℤ) : (toQ (coord x a b)).natDegree ≤ 2 := by
  simp only [toQ,coe_mapRingHom,coord,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,map_C,map_X]
  apply natDegree_add_le_of_degree_le
  · exact natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))
  exact (natDegree_C_mul_le _ _).trans (by simp)

def plug (x y : ℚ[X]) : Q2 →+* ℚ[X] := eval₂RingHom (eval₂RingHom C x) y
theorem plugX (x y : ℚ[X]) : plug x y (C X) = x := by
  rw [plug,coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_X]
theorem plugY (x y : ℚ[X]) : plug x y X = y := eval₂_X _ _
theorem changeRing (x y : ℤ[X]) :
    toQ.comp (bindXY x y) = (plug (toQ x) (toQ y)).comp rationalize := by
  apply bindUnique <;> simp [rationalize,bindX,bindY,plugX,plugY]

theorem rationalMap (U : Bi) : rationalize U = U.map toQ := by
  have e : rationalize = Polynomial.mapRingHom toQ := by
    apply bindUnique <;> simp [rationalize,bindX,bindY,toQ]
  exact DFunLike.congr_fun e U

theorem restrictSize {P : Bi[X]} {d : ℕ} (h : Admissible P d) (w : Arc) (i : ℕ) :
    ((rationalize (restrictP P w)).coeff i).natDegree ≤ 2*d+2*d := by
  rw [rationalMap,restrictP,Polynomial.map_map,changeRing,← Polynomial.map_map,coeff_map]
  exact (h.size i).axes.quadBound _ (by rw [plugX]; apply coordDeg)
    (by rw [plugY]; apply coordDeg)
#print axioms restrictSize
end LiftWeight
end
end HeightDet
