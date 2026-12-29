import PlaneCost
open Polynomial Finset
namespace HeightDet.LiftWeight
noncomputable section
abbrev Rect (W k : ℕ) := Fin W × Fin k
def wt {W k : ℕ} (u B : ℕ) (i : Rect W k) := u*i.1.val+B*i.2.val
def width (B : ℕ) := 100*(B+1)
theorem weightSum (W k u B : ℕ) :
    2*(∑ i : Rect W k, wt u B i) ≤ u*k*W*W + 2*B*k*k*W := by
  rw [Fintype.sum_prod_type]
  simp only [wt,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) W, Fin.sum_univ_eq_sum_range (fun i => i) k,
    sum_range_id,sum_range_id]
  have h (n : ℕ) : 2*(n*(n-1)/2) ≤ n*n :=
    (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  nlinarith only [Nat.mul_le_mul_left (u*k) (h W),
    Nat.mul_le_mul_left (W*B) (h k), Nat.zero_le (W*B*k*k)]

theorem saveLower (N : ℕ) : N*N ≤ 2*saving N + N := by
  unfold saving
  rw [mul_add,mul_one]
  omega

def mode (k u t : ℕ) := (k = 3 ∧ u = 45 ∧ t = 16) ∨ (k = 2 ∧ u = 25 ∧ t = 14)
theorem wtBudget {k u t : ℕ} (B : ℕ) (h : mode k u t) :
    (∑ i : Rect (width B) k, wt u B i) + 1 ≤ t*saving (width B*k) := by
  have a := weightSum (width B) k u B
  have b := saveLower (width B*k)
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    unfold width at * <;> nlinarith
#print axioms wtBudget
end
end HeightDet.LiftWeight
