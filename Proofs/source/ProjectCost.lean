import ProjectJet
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 1800000
abbrev BasisIdx := Fin 45 × Fin 7
def term {R : Type} [CommRing R] (a b c : R) (i : BasisIdx) :=
  a^i.1.val*b^i.2.val*c^(50-i.1.val-i.2.val)
def test (i : BasisIdx) : Bi := C (X^i.1.val)*X^i.2.val
theorem sizeEq (i : BasisIdx) : i.1.val+i.2.val+(50-i.1.val-i.2.val) = 50 := by omega
theorem termBound {x y z : ℤ} {n : ℕ} (a : |x| ≤ (n:ℤ)^3) (b : |y| ≤ (n:ℤ)^3)
    (c : |z| ≤ (n:ℤ)^3) (i : BasisIdx) : |term x y z i| ≤ ((n:ℤ)^3)^50 := by
  rw [term,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  have h := congrArg (fun k : ℕ => ((n:ℤ)^3)^k) (sizeEq i)
  simp only [pow_add] at h
  rw [← h]
  gcongr

set_option exponentiation.threshold 110000 in
theorem budget {p n : ℕ} (hn : Nat.factorial 315 ≤ n) (hp : n < p) :
    (Nat.factorial (Fintype.card BasisIdx) : ℤ) *
      (∏ _ : BasisIdx, ((n:ℤ)^3)^50) < (p:ℤ)^saving (Fintype.card BasisIdx) := by
  have t : Fintype.card BasisIdx = 315 := by simp [BasisIdx]
  rw [prod_const,card_univ,t,← pow_mul,← pow_mul]
  have pos := (Nat.factorial_pos 315).trans_le hn
  have a : Nat.factorial 315*n^(3*(50*315)) < p^saving 315 := by
    apply (Nat.mul_le_mul_right _ hn).trans_lt
    rw [← pow_succ']
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left hp (show saving 315 ≠ 0 by decide))
    exact Nat.pow_le_pow_right pos (by decide)
  exact_mod_cast a

theorem testApprox {a b c x y m : ℤ} (h : a ≡ x*c [ZMOD m]) (g : b ≡ y*c [ZMOD m])
    (i : BasisIdx) : m ∣ term a b c i - (line (test i) x).eval y*c^50 := by
  have t : term a b c i ≡ term (x*c) (y*c) c i [ZMOD m] :=
    ((h.pow _).mul (g.pow _)).mul_right _
  have e : term (x*c) (y*c) c i = (line (test i) x).eval y*c^50 := by
    simp [term,line,test,mul_pow]
    have l := congrArg (fun k : ℕ => c^k) (sizeEq i)
    simp only [pow_add] at l
    rw [← l]; ring
  rw [← e]
  exact Int.modEq_iff_dvd.mp t.symm
#print axioms budget
#print axioms testApprox
end
end TraceSeven.Projective
