import WeightedCost
namespace HeightDet.LiftWeight
def startPath (E : ℕ) := max 2 (Nat.factorial (width (72*E)*3))
theorem liftScale {n E : ℕ} (hn : (startPath E)^4 ≤ n) :
    ∃ m : ℕ, 2 ≤ m ∧ n ≤ m^4 ∧ m^4 ≤ 16*n ∧
      ∀ k ≤ 3, Nat.factorial (width (72*E)*k) ≤ m := by
  have e : ∃ m : ℕ, n ≤ m^4 := ⟨n,Nat.le_self_pow (by decide) _⟩
  let m := Nat.find e
  have a : n ≤ m^4 := Nat.find_spec e
  have l : startPath E ≤ m := le_of_not_gt fun t =>
    (Nat.pow_lt_pow_left t (by decide : 4 ≠ 0)).not_ge (hn.trans a)
  obtain ⟨p,q⟩ := max_le_iff.mp l
  refine ⟨m,p,a,?_,fun k hk => (Nat.factorial_le (Nat.mul_le_mul_left _ hk)).trans q⟩
  have b : (m-1)^4 < n := lt_of_not_ge (Nat.find_min e (show m-1 < m by omega))
  calc
    m^4 ≤ (2*(m-1))^4 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ b.le

theorem paramSize {j : ℤ} {n m e : ℕ} (p : 2 ≤ m) (q : n ≤ m^4)
    (h : |j| ≤ 2*(n:ℤ)^e) : |j| ≤ (m:ℤ)^(4*e+1) := by
  apply h.trans
  rw [pow_succ',pow_mul]
  exact mul_le_mul (by exact_mod_cast p) (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast q) _) (by positivity) (by positivity)

theorem modelScale {H n m : ℕ} (a : H ≤ n^18) (b : n ≤ m^4) (E : ℕ) :
    H^E ≤ m^(72*E) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact a.trans (by rw [show 72=4*18 by decide,pow_mul]; exact Nat.pow_le_pow_left b _)
end HeightDet.LiftWeight
