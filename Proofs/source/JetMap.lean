import JetRoot
open Polynomial TrivSqZeroExt
namespace Sectional
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra (T K) L]

theorem testC (y : L) (v : T K) : test y (C v) = jet L v :=
  eval₂_C _ _

theorem flat (y : L) (s : K[X]) : (test y (s.map (algebraMap K (T K)))).snd = 0 := by
  induction s using Polynomial.induction_on with
  | C a =>
    rw [map_C,testC]
    change (jet L (liftP (C a))).snd = 0
    rw [jetLift,snd_mk,derivative_C,map_zero]
  | add p q hp hq =>
    rw [Polynomial.map_add,map_add,snd_add,hp,hq,add_zero]
  | monomial n a hp =>
    rw [pow_succ,← mul_assoc]
    have e : test (K := K) y X = inl y := eval₂_X _ _
    rw [Polynomial.map_mul,map_X,map_mul,e,snd_mul,snd_inl,hp,smul_zero,smul_zero,add_zero]

def term (a p : K[X]) : (T K)[X] := C (liftP a) * p.map (algebraMap K (T K))

variable [Algebra K L] [IsScalarTower K (T K) L]
theorem evalMap (y : L) (s : K[X]) : aeval y (s.map (algebraMap K (T K))) = aeval y s := by
  rw [aeval_def,eval₂_map,aeval_def]
  congr 1
  apply RingHom.ext
  intro x
  exact (IsScalarTower.algebraMap_apply K (T K) L x).symm

theorem evalTerm (y : L) (a p : K[X]) :
    aeval y (term a p) = atT L a * aeval y p := by
  rw [term,map_mul,aeval_C,evalMap]; rfl

theorem sndTerm (y : L) (a p : K[X]) :
    (test y (term a p)).snd = atT L (derivative a) * aeval y p := by
  rw [term,map_mul,testC,snd_mul,flat,smul_zero,zero_add,testFst,evalMap,jetLift,snd_mk]
  rfl
end
end Sectional
