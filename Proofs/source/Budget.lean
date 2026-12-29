import SurfaceDet
import Mathlib.Tactic.Linarith
open Finset
namespace HeightDet

abbrev Rows (D : ℕ) := Σ i : Fin D, Fin (i.val+1) × Fin 7
def cost (E : ℕ) {D : ℕ} (i : Rows D) := i.1.val + 6*E

theorem count (D : ℕ) : 2*Fintype.card (Rows D) = 7*D*(D+1) := by
  simp only [Rows,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i+1)*7)]
  induction D with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

theorem total (D E : ℕ) :
    6*(∑ i : Rows D, cost E i) = 7*D*(D+1)*(2*D+18*E-2) := by
  simp only [Rows,Fintype.sum_sigma,cost,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_fin,smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i+1)*7*(i+6*E))]
  induction D with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih]
    cases d with
    | zero => simp; ring
    | succ d =>
      rw [show 2*(d+1)+18*E-2 = 2*d+18*E by omega,
        show 2*(d+1+1)+18*E-2 = 2*d+2+18*E by omega]
      ring

def cutoff (E : ℕ) := 500*(E+1)
def order (E : ℕ) := 1300*(E+1)

theorem margin (E : ℕ) :
    18*((∑ i : Rows (cutoff E), cost E i)+1) <
      7*exponent (Fintype.card (Rows (cutoff E))) (order E) := by
  have a := total (cutoff E) E
  have b := congrArg (fun t => t * order E) (count (cutoff E))
  unfold exponent
  have z : 2*cutoff E+18*E-2 = 1018*E+998 := by unfold cutoff; omega
  rw [z] at a
  have h : 18*(7*cutoff E*(cutoff E+1)*(1018*E+998)+6) +
      7*(order E*(order E+1)*(order E+2)) <
      21*(7*cutoff E*(cutoff E+1)*order E) := by
    unfold order cutoff
    ring_nf
    omega
  rw [← a,← b,mul_assoc 2] at h
  omega

theorem affordable {p H : ℕ} (E : ℕ) (hp : 1 < p) (h : H^7 ≤ p^18)
    (large : Nat.factorial (Fintype.card (Rows (cutoff E))) ≤ H) :
    (Nat.factorial (Fintype.card (Rows (cutoff E))) : ℤ) *
      (∏ i : Rows (cutoff E), (H:ℤ) ^ cost E i) <
      (p:ℤ)^exponent (Fintype.card (Rows (cutoff E))) (order E) := by
  let S := ∑ i : Rows (cutoff E), cost E i
  let M := exponent (Fintype.card (Rows (cutoff E))) (order E)
  rw [Finset.prod_pow_eq_pow_sum]
  have a : (H^(S+1))^7 < (p^M)^7 := by
    rw [← pow_mul,mul_comm (S+1),pow_mul,← pow_mul p M,mul_comm M]
    apply (Nat.pow_le_pow_left h (S+1)).trans_lt
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right hp (margin E)
  have b : H^(S+1) < p^M := lt_of_not_ge
    (fun t => a.not_ge (Nat.pow_le_pow_left t 7))
  rw [pow_succ'] at b
  exact_mod_cast (Nat.mul_le_mul_right (H^S) large).trans_lt b
end HeightDet
