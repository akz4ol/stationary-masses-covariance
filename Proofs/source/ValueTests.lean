import FixedChart
open Polynomial Sectional GenericSeven
namespace FixedMass
noncomputable section
variable {K : Type} [Field K] {a b c : K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem denZero (u : Mass a b c) (x y z : K) :
    (den ![a,b,x,y,z]).eval 0 ≠ 0 := by
  have e : (den ![a,b,x,y,z]).eval 0 = (a*b*c)^2 * (-(a*c*(c+a)))^2 := by
    simp only [den,Matrix.cons_val_zero,Matrix.cons_val_one,eval_mul,eval_pow,eval_add,
      eval_sub,eval_neg,eval_one,eval_X,eval_C,show 1-a-b=c by linear_combination -u.total]
    ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero u.na u.nb) u.nc))
    (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero u.na u.nc) u.ca)))

theorem numDiag (u : Mass a b c) : (num ![a,b,0,0,0]).eval 1 ≠ 0 := by
  have e : (num ![a,b,0,0,0]).eval 1 = a*b*c^3*(a+b)^2*(2*c-1)^2 := by
    simp [num]
    have h : c = 1-a-b := by linear_combination u.total
    rw [h]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero u.na u.nb) (pow_ne_zero _ u.nc))
    (pow_ne_zero _ u.ab)) (pow_ne_zero _ (sub_ne_zero.mpr u.hc))

theorem evNum {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) (v : Fin 5 → R) :
    j ((num v).eval 1) = (num (j ∘ v)).eval 1 := by
  simp only [num,Function.comp_apply,eval_mul,eval_pow,eval_add,eval_sub,eval_neg,eval_one,
    eval_X,eval_C,map_mul,map_pow,map_add,map_sub,map_neg,map_one]

theorem numOne (u : Mass a b c) : (num (args a b c)).eval 1 ≠ 0 := by
  let A : K →+* R K := MvPolynomial.C
  let X : Fin 3 → R K := MvPolynomial.X
  let v : Fin 5 → R K :=
    ![A a,A b,A a*A b+X 0,A a*A c+X 1,A b*A c+X 2]
  let j := algebraMap (R K) (Fr K)
  have e : j ∘ v = args a b c := by
    funext t
    fin_cases t <;> simp [v,args,loc,coord,j,A,X]
  rw [← e,← evNum]
  apply (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr
  let y : Fin 3 → K := ![-(a*b),-(a*c),-(b*c)]
  let f : R K →+* K := (MvPolynomial.aeval y).toRingHom
  have fx (i : Fin 3) : f (X i) = y i := MvPolynomial.aeval_X y i
  have fa (t : K) : f (A t) = t := MvPolynomial.aeval_C y t
  have z : f ∘ v = ![a,b,0,0,0] := by
    funext t
    fin_cases t <;> simp [v,fa,fx,y]
  intro h
  have m := evNum f v
  rw [h,map_zero,z] at m
  exact numDiag u m.symm
end
end FixedMass
