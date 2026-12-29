import Birational
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Separable
open Polynomial TrivSqZeroExt
namespace Sectional
noncomputable section
variable {K : Type} [Field K] (L : Type) [Field L] [Algebra (T K) L]
abbrev atT : K[X] →+* L := (algebraMap (T K) L).comp liftP
def jetP : K[X] →+* TrivSqZeroExt L L where
  toFun p := (atT L p, atT L (derivative p))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' p q := by simp only [map_add]; rfl
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · simp only [map_mul]; rfl
    · simp only [derivative_mul,map_add,map_mul]
      change _ * _ + _ * _ = atT L p * atT L (derivative q) + atT L (derivative p) * atT L q
      exact add_comm _ _

theorem unitJet (s : nonZeroDivisors K[X]) : IsUnit (jetP L s.val) := by
  rw [isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
  exact (_root_.map_ne_zero (algebraMap (T K) L)).mpr (neP (nonZeroDivisors.ne_zero s.property))

def jet : T K →+* TrivSqZeroExt L L := IsLocalization.lift (unitJet (K := K) L)

theorem jetLift (p : K[X]) : jet L (liftP p) = (atT L p, atT L (derivative p)) :=
  IsLocalization.lift_eq (unitJet (K := K) L) p

theorem jetFst (x : T K) : (jet L x).fst = algebraMap (T K) L x := by
  have e : (fstHom L L L).toRingHom.comp (jet L) = algebraMap (T K) L := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
    apply RingHom.ext
    intro p
    change (jet L (liftP p)).fst = _
    rw [jetLift]
    rfl
  exact DFunLike.congr_fun e x
end
end Sectional
