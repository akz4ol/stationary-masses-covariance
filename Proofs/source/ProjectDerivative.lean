import ProjectSmall
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2400000
def equation (w : FitIdx → ℤ) : Bi :=
  ∑ i, C (C (w i)*X^i.1.val)*X^i.2.val
def slope (w : FitIdx → ℤ) (j : BasisIdx) := w (j.1,j.2.succ)*(j.2.val+1)
def flat (w : FitIdx → ℤ) (j : BasisIdx) := if j.2.val = 0 then w (j.1,0) else 0
def evalFit (w : FitIdx → ℤ) (a b c : ℤ) := ∑ i, mon a b c i*w i
def evalTest (w : BasisIdx → ℤ) (a b c : ℤ) := ∑ i, term a b c i*w i

theorem eqSize (w : FitIdx → ℤ) : (equation w).natDegree ≤ 7 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]; omega

theorem eqValue (w : FitIdx → ℤ) (x y : ℤ) :
    (line (equation w) x).eval y = evalFit w x y 1 := by
  simp only [line,equation,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,eval_finsetSum,eval_mul,eval_C,coe_evalRingHom,
    eval_pow,eval_X,evalFit,mon,one_pow,mul_one]
  apply sum_congr rfl
  intros; ring

theorem slopeValue (w : FitIdx → ℤ) (x y : ℤ) :
    dy (equation w) (x,y) = evalTest (slope w) x y 1 := by
  simp only [dy,line,equation,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_C,
    derivative_sum,derivative_C_mul_X_pow,eval_finsetSum,evalTest,term,slope,one_pow,mul_one]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.add_sub_cancel,Nat.cast_zero,
    mul_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one]
  apply sum_congr rfl
  intros; ring

theorem flatValue {w : FitIdx → ℤ} (h : slope w = 0) (x y z : ℤ) :
    evalFit w x y z = evalTest (flat w) x y z*z := by
  unfold evalFit evalTest
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  have u (j : Fin 7) : w (i,j.succ) = 0 := by
    have e := congrFun h (i,j)
    exact (mul_eq_zero.mp (show w (i,j.succ)*((j.val:ℤ)+1)=0 from e)).resolve_right (by omega)
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp [mon,term,flat,u]
  rw [show 51-i.val = 50-i.val+1 by omega,pow_succ]; ring
#print axioms slopeValue
end
end TraceSeven.Projective
