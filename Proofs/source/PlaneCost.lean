import PlaneLift
import Mathlib.Algebra.BigOperators.Intervals
open Polynomial Finset
namespace HeightDet
noncomputable section
abbrev Test := Fin 24 × Fin 3
def height (i : Test) := i.1.val + i.2.val

theorem sumHeight : ∑ i : Test, height i = 900 := by
  rw [Fintype.sum_prod_type]
  simp only [height,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) 24,Fin.sum_univ_eq_sum_range (fun i => i) 3]
  rw [sum_range_id,sum_range_id]
  decide

set_option exponentiation.threshold 12000 in
theorem planeCost {p n : ℕ} (hn : Nat.factorial 72 ≤ n) (hp : n^4 < p) :
    (Nat.factorial (Fintype.card Test) : ℤ) *
      (∏ i : Test, ((n:ℤ)^11)^height i) < (p:ℤ)^saving (Fintype.card Test) := by
  have t : Fintype.card Test = 72 := by simp [Test]
  rw [prod_pow_eq_pow_sum,sumHeight,t,← pow_mul]
  have pos := (Nat.factorial_pos 72).trans_le hn
  have a : Nat.factorial 72 * n^(11*900) < p^saving 72 := by
    apply (Nat.mul_le_mul_right _ hn).trans_lt
    rw [← pow_succ']
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left hp (show saving 72 ≠ 0 by decide))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pos (by decide)
  exact_mod_cast a

def testPoly (i : Test) : Bi := C (X^i.1.val) * X^i.2.val
def entry (x y : ℤ) (i : Test) := x^i.1.val * y^i.2.val

theorem planeRelation {S : Type} [Fintype S] {p n : ℕ}
    (F : Bi) (x y : S → ℤ) (r s b : ℤ)
    (root : ∀ i, (line F (x i)).eval (y i) = 0)
    (same : ∀ i, (p:ℤ) ∣ x i - r)
    (start : ∀ i, y i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1)
    (hn : Nat.factorial 72 ≤ n) (hp : n^4 < p)
    (hx : ∀ i, |x i| ≤ (n:ℤ)^11) (hy : ∀ i, |y i| ≤ (n:ℤ)^11) :
    ∃ c : Test → ℚ, c ≠ 0 ∧ ∀ i, ∑ j, c j * (entry (x i) (y i) j : ℚ) = 0 := by
  apply auxiliary (fun i => entry (x i) (y i))
  intro f
  refine planeDet (p := p) F (x ∘ f) (y ∘ f) r s b
    (fun i => root (f i)) (fun i => same (f i)) (fun i => start (f i))
    (fun i => inv (f i)) testPoly _ ?_ _ ?_ (planeCost hn hp)
  · intro i j
    simp [entry,line,testPoly]
  · intro i j
    simp only [Matrix.of_apply,entry,abs_mul,abs_pow,height,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx _) _)
      (pow_le_pow_left₀ (abs_nonneg _) (hy _) _) (by positivity) (by positivity)
end
end HeightDet
