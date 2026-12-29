import Mathlib.FieldTheory.AbelRuffini
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
open Polynomial
namespace LowRad
noncomputable section
abbrev R := solvableByRad ℚ ℂ
set_option maxHeartbeats 1400000

local macro "fieldmem" : tactic =>
  `(tactic| repeat' first | assumption | apply one_mem | apply zero_mem | apply ofNat_mem | apply pow_mem | apply div_mem | apply sub_mem | apply add_mem | apply neg_mem | apply mul_mem)

theorem quad {a b x : ℂ} (ha : a ∈ R) (hb : b ∈ R)
    (h : x^2+a*x+b = 0) : x ∈ R := by
  have h2 : x+a/2 ∈ R := by
    apply solvableByRad.rad_mem (n := 2) (by decide)
    rw [show (x+a/2)^2 = a^2/4-b by linear_combination h]
    fieldmem
  rw [show x = (x+a/2)-a/2 by ring]
  fieldmem

theorem depressed {p q x : ℂ} (hp : p ∈ R) (hq : q ∈ R)
    (h : x^3+p*x+q = 0) : x ∈ R := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (x^2+4*p/3) (n := 2) (by decide)
  let y := (x+s)/2
  let z := (x-s)/2
  have add : y+z = x := by dsimp [y,z]; ring
  have prod : y*z = -p/3 := by dsimp [y,z]; linear_combination -hs/4
  have sum : y^3+z^3 = -q := by
    rw [show y^3+z^3 = (y+z)^3-3*(y*z)*(y+z) by ring,add,prod]
    linear_combination h
  have e : y^3*z^3 = (-p/3)^3 := by rw [← mul_pow,prod]
  have m : (-p/3)^3 ∈ R := by fieldmem
  have l : y ∈ R := by
    apply solvableByRad.rad_mem (n := 3) (by decide)
    apply quad hq m
    linear_combination y^3*sum - e
  have r : z ∈ R := by
    apply solvableByRad.rad_mem (n := 3) (by decide)
    apply quad hq m
    linear_combination z^3*sum - e
  rw [← add]
  exact add_mem l r

theorem cubic {a b c x : ℂ} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (h : x^3+a*x^2+b*x+c = 0) : x ∈ R := by
  have e : x+a/3 ∈ R := by
    apply depressed (p := b-a^2/3) (q := c-a*b/3+2*a^3/27)
    · fieldmem
    · fieldmem
    linear_combination h
  rw [show x = (x+a/3)-a/3 by ring]
  fieldmem

theorem resolvent (p q r : ℂ) :
    ∃ s : ℂ, s^3+2*p*s^2+(p^2-4*r)*s+ -(q^2) = 0 := by
  let f : ℂ[X] := X^3+C (2*p)*X^2+C (p^2-4*r)*X+C (-(q^2))
  have d : f.natDegree = 3 := by unfold f; compute_degree!
  obtain ⟨s,e⟩ := IsAlgClosed.exists_root f (fun h => by
    have := natDegree_eq_of_degree_eq_some (n := 0) h
    omega)
  exact ⟨s,by simpa only [IsRoot.def,f,eval_add,eval_mul,eval_pow,eval_X,eval_C] using e⟩

theorem ferrari {p q r x : ℂ} (hp : p ∈ R) (hq : q ∈ R) (hr : r ∈ R)
    (h : x^4+p*x^2+q*x+r = 0) : x ∈ R := by
  obtain ⟨s,e⟩ := resolvent p q r
  have hs : s ∈ R := by
    apply cubic _ _ _ e <;> fieldmem
  by_cases z : s = 0
  · rw [z] at e
    have w : q = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination -e)
    apply solvableByRad.rad_mem (n := 2) (by decide)
    apply quad hp hr
    linear_combination h - x*w
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq s (n := 2) (by decide)
  have mu : u ∈ R := solvableByRad.rad_mem (n := 2) (by decide) (hu.symm ▸ hs)
  have nu : u ≠ 0 := fun j => z (by rw [← hu,j]; norm_num)
  rw [← hu] at e
  have factor :
      (x^2-u*x+((p+s)/2+q/(2*u))) * (x^2+u*x+((p+s)/2-q/(2*u))) = 0 := by
    rw [← hu]
    field_simp
    linear_combination 4*u^2*h + e
  rcases mul_eq_zero.mp factor with a|a
  · rw [sub_eq_add_neg, ← neg_mul] at a
    apply quad _ _ a <;> fieldmem
  apply quad _ _ a <;> fieldmem

theorem quartic {a b c d x : ℂ} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hd : d ∈ R) (h : x^4+a*x^3+b*x^2+c*x+d = 0) : x ∈ R := by
  have e : x+a/4 ∈ R := by
    apply ferrari (p := b-3*a^2/8) (q := c-a*b/2+a^3/8)
      (r := d-a*c/4+a^2*b/16-3*a^4/256)
    · fieldmem
    · fieldmem
    · fieldmem
    linear_combination h
  rw [show x = (x+a/4)-a/4 by ring]
  fieldmem
#print axioms quartic
end
end LowRad
