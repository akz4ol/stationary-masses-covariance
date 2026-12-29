import Shear
open Polynomial Finset
namespace HeightDet
noncomputable section
set_option maxHeartbeats 2400000
def quad (F : Q2) := Axes F 2 ∧ (F.coeff 1).coeff 2 = 0 ∧
    (F.coeff 2).coeff 1 = 0 ∧ (F.coeff 2).coeff 2 = 0

def diag (r : ℤ) := (Polynomial.mapRingHom (evalRingHom (0:ℚ))).comp (slide r)

theorem diagX (r : ℤ) : diag r (C X) = C (r:ℚ)*X := by
  simp [diag,slide,putX]
theorem diagY (r : ℤ) : diag r X = X := by simp [diag,slide,putY]

theorem expandTwo {R : Type} [CommRing R] (P : R[X]) (h : P.natDegree ≤ 2) :
    P = C (P.coeff 0) + C (P.coeff 1)*X + C (P.coeff 2)*X^2 := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' P (n := 3) (by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one]

theorem diagC (r : ℤ) (P : ℚ[X]) (h : P.natDegree ≤ 2) :
    diag r (C P) = C (P.coeff 0) + C (P.coeff 1*(r:ℚ))*X +
      C (P.coeff 2*(r:ℚ)^2)*X^2 := by
  have e (q : ℚ) : diag r (C (C q)) = C q := scalarMap _ C _
  conv_lhs => rw [expandTwo P h]
  simp only [map_add,map_mul,map_pow,e,diagX]
  ring

theorem diagHigh {F : Q2} (h : Axes F 2) (r : ℤ) :
    (diag r F).coeff 3 = (F.coeff 1).coeff 2*(r:ℚ)^2 + (F.coeff 2).coeff 1*(r:ℚ) ∧
    (diag r F).coeff 4 = (F.coeff 2).coeff 2*(r:ℚ)^2 := by
  have e : diag r F = diag r (C (F.coeff 0)) + diag r (C (F.coeff 1))*X +
      diag r (C (F.coeff 2))*X^2 := by
    conv_lhs => rw [expandTwo F h.snd]
    rw [map_add,map_add,map_mul,map_mul,map_pow,diagY]
  rw [e,diagC r _ (h.size 0),diagC r _ (h.size 1),diagC r _ (h.size 2)]
  simp only [coeff_add,coeff_mul_X_pow',coeff_mul_X,coeff_C]
  norm_num

theorem quadOfLow {F : Q2} (h : Axes F 2)
    (a : (slide 1 F).natDegree ≤ 2) (b : (slide (-1) F).natDegree ≤ 2) : quad F := by
  have l (r : ℤ) (d : (slide r F).natDegree ≤ 2) : (diag r F).natDegree ≤ 2 :=
    natDegree_map_le.trans d
  obtain ⟨u,v⟩ := diagHigh h 1
  have t := (diagHigh h (-1)).1
  rw [coeff_eq_zero_of_natDegree_lt ((l 1 a).trans_lt (by decide : 2 < 3))] at u
  rw [coeff_eq_zero_of_natDegree_lt ((l 1 a).trans_lt (by decide : 2 < 4))] at v
  rw [coeff_eq_zero_of_natDegree_lt ((l (-1) b).trans_lt (by decide : 2 < 3))] at t
  norm_num at u v t
  exact ⟨h,by linarith,by linarith,by linarith⟩
end
end HeightDet
