import Maximal
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Analysis.Complex.Polynomial.Basic
open Polynomial Module
namespace SevenPencil
noncomputable section
set_option maxHeartbeats 3000000

structure Data (K : Type) [Field K] where
  G : K[X]
  B : K[X]
  gd : G.natDegree = 5
  bd : B.natDegree ≤ 6
  simple : G.Separable
  cop : IsCoprime (X^2 * G) B
  g0 : G.eval 0 ≠ 0
  b0 : B.eval 0 ≠ 0

variable {K : Type} [Field K] (D : Data K)
theorem lc : D.G.leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (by intro z; have := D.gd; simp [z] at this)
def raw : K[X][X] := (D.B.map C)*C X + (X^2 * D.G).map C
theorem rawIrr : Irreducible (raw D) := by
  suffices h : Irreducible (Bivariate.swap (raw D)) by rwa [MulEquiv.irreducible_iff] at h
  rw [raw,map_add,map_mul,Bivariate.swap_map_C,Bivariate.swap_X,Bivariate.swap_map_C]
  exact irreducible_C_mul_X_add_C (by intro h; exact D.b0 (by rw [h,eval_zero])) D.cop.symm.isRelPrime

theorem rawDegree : (raw D).natDegree = 7 := by
  have e : (X^2*D.G).natDegree = 7 := by
    rw [natDegree_mul (by simp) (by intro h; have := D.gd; simp [h] at this),natDegree_X_pow,D.gd]
  have l : (D.B.map (C : K →+* K[X]) * C X).natDegree ≤ 6 :=
    natDegree_mul_le.trans (by rw [natDegree_map,natDegree_C]; simpa using D.bd)
  rw [raw,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_map,e]; omega),natDegree_map,e]

abbrev T (K : Type) [Field K] := FractionRing K[X]
abbrev emb := algebraMap K[X] (T K)
def p := (raw D).map (emb (K := K))

theorem pirr : Irreducible (p D) := by
  have prim := (rawIrr D).isPrimitive (by rw [(rawDegree D)]; decide)
  exact (prim.irreducible_iff_irreducible_map_fraction_map).mp (rawIrr D)
theorem pd : (p D).natDegree = 7 := by
  exact (natDegree_map_of_leadingCoeff_ne_zero emb ((map_ne_zero_iff _
    (IsFractionRing.injective K[X] (T K))).mpr (leadingCoeff_ne_zero.mpr (rawIrr D).ne_zero))).trans (rawDegree D)
end
end SevenPencil
