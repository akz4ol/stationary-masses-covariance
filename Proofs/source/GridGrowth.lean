import GridRoot
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
open Polynomial
namespace TraceSeven
set_option maxHeartbeats 1600000

theorem rootSize {p : ℤ[X]} (hp : p ≠ 0) {z : ℤ} (r : p.eval z = 0) :
    z.natAbs ≤ p.trailingCoeff.natAbs := by
  by_cases hz : z = 0
  · simp [hz]
  apply Int.natAbs_le_of_dvd_ne_zero _ (trailingCoeff_nonzero_iff_nonzero.mpr hp)
  obtain ⟨f,hf⟩ : X^p.natTrailingDegree ∣ p := X_pow_dvd_iff.mpr
    (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  have w : f.IsRoot z := by
    rw [hf,eval_mul,eval_pow,eval_X] at r
    exact (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ hz)
  have e : p.trailingCoeff = f.coeff 0 := by
    have s := coeff_X_pow_mul f p.natTrailingDegree 0
    rw [← hf,zero_add] at s
    exact s
  rw [e]
  exact w.dvd_coeff_zero

theorem plusBound {x y : ℤ} {H A B : ℕ} (h : 2 ≤ H)
    (a : x.natAbs ≤ H^A) (b : y.natAbs ≤ H^B) :
    (x+y).natAbs ≤ H^(max A B+1) := by
  have t := Nat.pow_le_pow_right (by omega : 0 < H) (le_max_left A B)
  have u := Nat.pow_le_pow_right (by omega : 0 < H) (le_max_right A B)
  rw [pow_succ]
  apply (Int.natAbs_add_le _ _).trans
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  omega

def Small (H : ℕ) (f : Grid →+* ℤ) :=
  ∀ i, (f (MvPolynomial.X i)).natAbs ≤ H

theorem growth (p : Grid) : ∃ A : ℕ, ∀ H : ℕ, 2 ≤ H →
    ∀ f : Grid →+* ℤ, Small H f → (f p).natAbs ≤ H^A := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r.natAbs,fun H h f _ => ?_⟩
    have e : f (MvPolynomial.C r) = r := by
      simpa only [RingHom.comp_apply,Int.cast_id] using map_intCast (f.comp MvPolynomial.C) r
    rw [e]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h _)
  | add p r hp hr =>
    obtain ⟨A,a⟩ := hp
    obtain ⟨B,b⟩ := hr
    refine ⟨max A B+1,fun H h f s => ?_⟩
    rw [map_add]
    exact plusBound h (a H h f s) (b H h f s)
  | mul_X p i hp =>
    obtain ⟨A,a⟩ := hp
    refine ⟨A+1,fun H h f s => ?_⟩
    rw [map_mul,Int.natAbs_mul,pow_succ]
    exact Nat.mul_le_mul (a H h f s) (s i)

theorem evalGrowth (p : Grid[X]) (E : ℕ) : ∃ A : ℕ, ∀ H : ℕ, 2 ≤ H →
    ∀ f : Grid →+* ℤ, Small H f → ∀ z : ℤ, z.natAbs ≤ H^E →
      ((p.map f).eval z).natAbs ≤ H^A := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨A,a⟩ := hp
    obtain ⟨B,b⟩ := hr
    refine ⟨max A B+1,fun H h f s z w => ?_⟩
    rw [Polynomial.map_add,eval_add]
    exact plusBound h (a H h f s z w) (b H h f s z w)
  | monomial n r =>
    obtain ⟨A,a⟩ := growth r
    refine ⟨A+E*n,fun H h f s z w => ?_⟩
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X,Int.natAbs_mul,Int.natAbs_pow,
      pow_add,pow_mul]
    exact Nat.mul_le_mul (a H h f s) (Nat.pow_le_pow_left w _)

theorem heights {p : Grid[X]} (m : p.Monic) : ∃ E A : ℕ, ∀ H : ℕ, 2 ≤ H →
    ∀ f : Grid →+* ℤ, Small H f → ∀ z : ℤ, (p.map f).eval z = 0 →
      z.natAbs ≤ H^E ∧ ((p.map f).derivative.eval z).natAbs ≤ H^A := by
  choose B h using fun i => growth (p.coeff i)
  let E := p.support.sup B
  obtain ⟨A,a⟩ := evalGrowth p.derivative E
  refine ⟨E,A,fun H u f s z r => ?_⟩
  have w : z.natAbs ≤ H^E := by
    apply (rootSize (m.map f).ne_zero r).trans
    let i := (p.map f).natTrailingDegree
    have nz : (p.map f).coeff i ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr (m.map f).ne_zero
    rw [coeff_map] at nz
    have hi : i ∈ p.support := mem_support_iff.mpr (fun e => nz (by rw [e,map_zero]))
    change ((p.map f).coeff i).natAbs ≤ _
    rw [coeff_map]
    exact (h i H u f s).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup hi))
  rw [derivative_map]
  exact ⟨w,a H u f s z w⟩
#print axioms heights
end TraceSeven
