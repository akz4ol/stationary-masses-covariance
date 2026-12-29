import Birational
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
open Polynomial
namespace Sectional
noncomputable section
variable {K : Type} [Field K] [CharZero K]
def wr (p q : K[X]) := p * derivative q - derivative p * q

theorem wrConst {p q : K[X]} (nq : q ≠ 0) (h : wr p q = 0) :
    ∃ a : K, p = C a * q := by
  let f := ratio p q
  have eq : f.num*q = p*f.denom := by
    apply injP
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (neP f.denom_ne_zero) (neP nq)).mp f.num_div_denom
  have co := f.isCoprime_num_denom
  obtain ⟨k,hk⟩ := co.symm.dvd_of_dvd_mul_left (show f.denom ∣ f.num*q by
    rw [eq]; exact dvd_mul_left _ _)
  have nk : k ≠ 0 := right_ne_zero_of_mul (hk ▸ nq : f.denom*k ≠ 0)
  have he : p = f.num*k := by
    apply mul_right_cancel₀ f.denom_ne_zero
    rw [← eq,hk]; ring
  have w : f.num * derivative f.denom = derivative f.num * f.denom := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (f.num * derivative f.denom - derivative f.num * f.denom) *
      k^2 = 0 from ?_)).resolve_right (pow_ne_zero _ nk)
    rw [he,hk,wr,derivative_mul,derivative_mul] at h
    convert h using 1
    ring
  have dz : derivative f.denom = 0 := by
    have d := co.symm.dvd_of_dvd_mul_left (show f.denom ∣ f.num * derivative f.denom by
      rw [w]; exact dvd_mul_left _ _)
    by_contra hn
    exact (natDegree_derivative_lt (derivative_ne_zero.mp hn)).not_ge
      (natDegree_le_of_dvd d hn)
  rw [dz,mul_zero] at w
  have nz := (mul_eq_zero.mp w.symm).resolve_right f.denom_ne_zero
  refine ⟨f.num.coeff 0 / f.denom.coeff 0, ?_⟩
  have dd := eq_C_of_derivative_eq_zero dz
  have nd := eq_C_of_derivative_eq_zero nz
  rw [he,hk,← mul_assoc]
  congr 1
  rw [nd,dd]
  simp only [coeff_C_zero, ← C_mul]
  symm
  exact congrArg C (div_mul_cancel₀ (f.num.coeff 0) (b := f.denom.coeff 0) (fun z => f.denom_ne_zero (dd.trans (by rw [z,map_zero]))))

def det (p q r : K[X]) :=
  wr q r * derivative (derivative p) + wr r p * derivative (derivative q) +
  wr p q * derivative (derivative r)

omit [CharZero K] in
theorem cross (p q r : K[X]) : wr (wr r p) (wr p q) = p * det p q r := by
  simp only [det, wr, map_sub, derivative_mul]
  ring

theorem wrTop {p q : K[X]} (hp : p.natDegree = 7) (hq : q.natDegree ≤ 6)
    (nq : q ≠ 0) : wr p q ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := wrConst nq h
  rw [ha] at hp
  have b := natDegree_mul_le (p := C a) (q := q)
  rw [natDegree_C] at b
  omega

theorem detNe {p q r : K[X]} (hp : p.natDegree = 7) (hq : q.natDegree ≤ 6)
    (hr : r.natDegree ≤ 6) (nq : q ≠ 0) (free : ¬ ∃ a : K, r = C a * q) :
    det p q r ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := wrConst (wrTop hp hq nq) (show wr (wr r p) (wr p q) = 0 by
    rw [cross,h,mul_zero])
  have np : p ≠ 0 := by intro z; simp [z] at hp
  obtain ⟨b, hb⟩ := wrConst np (show wr (r + C a * q) p = 0 by
    rw [show wr (r + C a * q) p = wr r p - C a * wr p q by
      simp only [wr,map_add,derivative_mul,derivative_C]; ring,ha,sub_self])
  by_cases z : b = 0
  · rw [z,map_zero,zero_mul] at hb
    exact free ⟨-a, by rw [map_neg, neg_mul]; exact eq_neg_of_add_eq_zero_left hb⟩
  have t := natDegree_add_le r (C a * q)
  rw [hb,natDegree_C_mul z,hp] at t
  have d := natDegree_mul_le (p := C a) (q := q)
  rw [natDegree_C] at d
  omega
end
end Sectional
