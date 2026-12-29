import WeightedCost
open Polynomial Finset
namespace HeightDet.LiftWeight
noncomputable section
variable {k u t B n p : ℕ}
abbrev Basis (B k : ℕ) := Rect (width B) k
def sample {W k : ℕ} (x y : ℤ) (i : Rect W k) := x^i.1.val*y^i.2.val

theorem rectCost (h : mode k u t) (hn : Nat.factorial (width B*k) ≤ n)
    (hp : n^t < p) :
    (Nat.factorial (Fintype.card (Basis B k)) : ℤ) *
      (∏ i : Basis B k, (n:ℤ)^wt u B i) < (p:ℤ)^saving (Fintype.card (Basis B k)) := by
  have c : Fintype.card (Basis B k) = width B*k := by simp [Basis,Rect]
  rw [prod_pow_eq_pow_sum,c]
  have pos := (Nat.factorial_pos _).trans_le hn
  have w := wtBudget B h
  have nz : saving (width B*k) ≠ 0 := by intro z; rw [z,mul_zero] at w; omega
  have a : Nat.factorial (width B*k) * n^(∑ i : Basis B k, wt u B i) <
      p^saving (width B*k) := by
    apply (Nat.mul_le_mul_right _ hn).trans_lt
    rw [← pow_succ']
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left hp nz)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pos w
  exact_mod_cast a

theorem rectRelation {S : Type} [Fintype S] (h : mode k u t)
    (F : Bi) (x y : S → ℤ) (r s b : ℤ)
    (root : ∀ i, (line F (x i)).eval (y i) = 0)
    (same : ∀ i, (p:ℤ) ∣ x i - r)
    (start : ∀ i, y i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1)
    (hn : Nat.factorial (width B*k) ≤ n) (hp : n^t < p)
    (hx : ∀ i, |x i| ≤ (n:ℤ)^u) (hy : ∀ i, |y i| ≤ (n:ℤ)^B) :
    ∃ c : Basis B k → ℚ, c ≠ 0 ∧ ∀ i, ∑ j, c j * (sample (x i) (y i) j : ℚ) = 0 := by
  apply auxiliary (fun i => sample (x i) (y i))
  intro f
  refine planeDet (p := p) F (x ∘ f) (y ∘ f) r s b
    (fun i => root (f i)) (fun i => same (f i)) (fun i => start (f i))
    (fun i => inv (f i)) (fun i => C (X^i.1.val) * X^i.2.val) _ ?_ _ ?_ (rectCost h hn hp)
  · intro i j
    simp [sample,line]
  · intro i j
    simp only [Matrix.of_apply,sample,abs_mul,abs_pow,wt,pow_add,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx _) _)
      (pow_le_pow_left₀ (abs_nonneg _) (hy _) _) (by positivity) (by positivity)
#print axioms rectRelation
end
end HeightDet.LiftWeight
