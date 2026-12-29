import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Tactic.Linarith
open Polynomial Module IntermediateField
namespace Sectional
noncomputable section
variable {K : Type} [Field K]
abbrev T (K : Type) [Field K] := RatFunc K
abbrev liftP := algebraMap K[X] (T K)
def ratio (p q : K[X]) := liftP p / liftP q

theorem injP : Function.Injective (liftP (K := K)) := IsFractionRing.injective _ _
theorem neP {p : K[X]} (h : p ≠ 0) : liftP p ≠ 0 :=
  (map_ne_zero_iff _ injP).mpr h

theorem ratioDegree {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (co : IsCoprime p q) :
    finrank K⟮ratio p q⟯ (T K) = max p.natDegree q.natDegree := by
  let r := ratio p q
  have e : r.num*q = p*r.denom := by
    apply injP
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (neP r.denom_ne_zero) (neP hq)).mp r.num_div_denom
  have n : r.num ≠ 0 := RatFunc.num_ne_zero (div_ne_zero (neP hp) (neP hq))
  have a : p ∣ r.num := co.dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_right _ _)
  have b : q ∣ r.denom := co.symm.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left _ _)
  rw [RatFunc.finrank_eq_max_natDegree]
  exact congrArg₂ max (le_antisymm (natDegree_le_of_dvd (RatFunc.num_div_dvd p hq) hp)
    (natDegree_le_of_dvd a n)) (le_antisymm (natDegree_le_of_dvd (RatFunc.denom_div_dvd p q) hq)
    (natDegree_le_of_dvd b r.denom_ne_zero))

theorem birational {p q r : K[X]} (hp : p.natDegree = 7) (hq : q.natDegree ≤ 6)
    (hr : r.natDegree ≤ 6) (nq : q ≠ 0) (nr : r ≠ 0)
    (co : IsCoprime p q) (free : ¬ ∃ a, ratio r q = RatFunc.C a)
    (E : IntermediateField K (T K)) (u : ratio p q ∈ E) (v : ratio r q ∈ E) :
    E = ⊤ := by
  have np : p ≠ 0 := by intro z; simp [z] at hp
  have d := finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr u)
  rw [ratioDegree np nq co,hp,max_eq_left (by omega : q.natDegree ≤ 7)] at d
  apply IntermediateField.finrank_eq_one_iff_eq_top.mp
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d with a|a
  · exact a
  have b := finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr v)
  rw [a,RatFunc.finrank_eq_max_natDegree] at b
  have c : max (ratio r q).num.natDegree (ratio r q).denom.natDegree ≤ 6 :=
    max_le ((natDegree_le_of_dvd (RatFunc.num_div_dvd r nq) nr).trans hr)
      ((natDegree_le_of_dvd (RatFunc.denom_div_dvd r q) nq).trans hq)
  have deg := (ratio r q).natDegree_minpolyX
  have nz := (ratio r q).irreducible_minpolyX free
  have pos := nz.natDegree_pos
  rw [deg] at pos
  exact (not_le.mpr (show 6 < 7 by decide) ((Nat.le_of_dvd pos b).trans c)).elim
end
end Sectional
