import LineBase
open Polynomial HeightDet NormCount FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000
abbrev ACQ := AlgebraicClosure ℚ
def first (i : Idx) (v : Pair) : ℤ := i.1*v.1-(i.2.1:ℤ)*i.2.2.1
def restMass (i : Idx) : ℤ := (i.1:ℤ)-i.2.1-i.2.2.1
def second (i : Idx) (v : Pair) : ℤ := i.1*v.2-(i.2.1:ℤ)*restMass i
def third (i : Idx) : ℤ := (i.1:ℤ)*i.2.2.2-(i.2.2.1:ℤ)*restMass i
def entry (i : Idx) (z : ACQ) (x y t : ℚ) := aeval z (P (alpha i) (beta i) (gamma i) x y t)
variable {i : Idx}
theorem offsetEq (p : i.1 ≠ 0) (v : Pair) :
    (first i v:ℚ) = (i.1:ℚ)^2*(v.1/(i.1:ℚ)-alpha i*beta i) ∧
    (second i v:ℚ) = (i.1:ℚ)^2*(v.2/(i.1:ℚ)-alpha i*gamma i) ∧
    (third i:ℚ) = (i.1:ℚ)^2*(i.2.2.2/(i.1:ℚ)-beta i*gamma i) := by
  have n : (i.1:ℚ) ≠ 0 := by exact_mod_cast p
  unfold first second third restMass gamma alpha beta
  push_cast
  constructor
  · field_simp
  constructor <;> field_simp

theorem thirdNe (h : valid i) (p : i.1 ≠ 0) : third i ≠ 0 := by
  have r := (offsetEq p (0,0)).2.2
  have n : (i.1:ℚ) ≠ 0 := by exact_mod_cast p
  exact fun e => (mul_ne_zero (pow_ne_zero 2 n) (sub_ne_zero.mpr h.2))
    (r.symm.trans (by rw [e,Int.cast_zero]))

theorem netSum (h : valid i) (z : ACQ) (x y t : ℚ) : entry i z x y t =
    algebraMap ℚ ACQ x * entry i z 1 0 0 + algebraMap ℚ ACQ y * entry i z 0 1 0 +
    algebraMap ℚ ACQ t * entry i z 0 0 1 := by
  unfold entry
  rw [linearNet (show Mass (alpha i) (beta i) (gamma i) from h.1) x y t]
  simp only [map_add,map_mul,aeval_C]

theorem nonvanishing (h : valid i) (z : ACQ) :
    entry i z 1 0 0 ≠ 0 ∨ entry i z 0 1 0 ≠ 0 ∨ entry i z 0 0 1 ≠ 0 := by
  have u : Mass (alpha i) (beta i) (gamma i) := h.1
  by_contra! w
  have q := u.map (algebraMap ℚ ACQ)
  apply noCommon q z
  intro x y t
  simp only [entry,aeval_def,← eval_map,Pmap,map_one,map_zero] at w
  rw [linearNet q x y t]
  simp only [eval_add,eval_mul,w.1,w.2.1,w.2.2,mul_zero,add_zero]
#print axioms nonvanishing
end
end TraceSeven
