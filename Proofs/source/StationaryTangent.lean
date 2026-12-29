import JetMap
import Wronskian
import Fiber
import Mathlib.Tactic.LinearCombination
open Polynomial TrivSqZeroExt
namespace Sectional
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra (T K) L]
  [Algebra K L] [IsScalarTower K (T K) L]

def tangent (p q r : K[X]) := term (wr q r) p + term (wr r p) q + term (wr p q) r

theorem cyclic (p q r : K[X]) : det q r p = det p q r := by unfold det; ring

theorem project {p q r : K[X]} {y : L} (hy : IsIntegral (T K) y)
    [CharZero K] (nd : det p q r ≠ 0)
    (a : aeval y (tangent p q r) = 0) (b : aeval y (derivative (tangent p q r)) = 0) :
    aeval y p * atT L q = aeval y q * atT L p := by
  have h := congrArg TrivSqZeroExt.snd (testZero hy a b)
  simp only [tangent,map_add,evalTerm] at a
  simp only [tangent,map_add,snd_add,sndTerm,snd_zero] at h
  have nz : atT L (det p q r) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap (T K) L)).mpr (neP nd)
  apply mul_right_cancel₀ nz
  rw [mul_assoc,mul_assoc,← map_mul,← map_mul,← cross p q r,
    ← cyclic p q r,← cross q r p]
  have expand (s t : K[X]) : wr s t = s * derivative t - derivative s * t := rfl
  rw [expand (wr p q),expand (wr r p)]
  simp only [map_sub,map_mul]
  linear_combination atT L (wr p q) * h - atT L (derivative (wr p q)) * a

theorem unique [CharZero K] {p q r : K[X]} (hp : p.natDegree = 7) (hq : q.natDegree ≤ 6)
    (hr : r.natDegree ≤ 6) (nq : q ≠ 0) (nr : r ≠ 0)
    (co : IsCoprime p q) (free : ¬ ∃ a : K, r = C a * q)
    {y : L} (hy : IsIntegral (T K) y)
    (a : aeval y (tangent p q r) = 0) (b : aeval y (derivative (tangent p q r)) = 0) :
    y = algebraMap (T K) L RatFunc.X := by
  have nd := detNe hp hq hr nq free
  have u := project hy nd a b
  have e : tangent q r p = tangent p q r := by unfold tangent; ring
  have v := project hy (show det q r p ≠ 0 by rw [cyclic]; exact nd)
    (by rw [e]; exact a) (by rw [e]; exact b)
  have nt : atT L q ≠ 0 := (_root_.map_ne_zero (algebraMap (T K) L)).mpr (neP nq)
  have ny : aeval y q ≠ 0 := by
    intro z
    rw [z,zero_mul] at u
    exact (aeval_ne_zero_of_isCoprime co y).resolve_right (not_not.mpr z) ((mul_eq_zero.mp u).resolve_right nt)
  apply recover hp hq hr nq nr co _ y
  · rw [ratio,map_div₀]
    exact (div_eq_div_iff ny nt).mpr (u.trans (mul_comm _ _))
  · rw [ratio,map_div₀]
    exact (div_eq_div_iff ny nt).mpr (v.symm.trans (mul_comm _ _))
  · rintro ⟨a',ha⟩
    apply free
    refine ⟨a',injP ?_⟩
    rw [map_mul,RatFunc.algebraMap_C]
    exact (div_eq_iff (neP nq)).mp ha
end
end Sectional
