import PlanePerm
open Finset
namespace TraceSeven.Lattice
set_option maxHeartbeats 2400000
theorem telescope {m s x A : ℕ} (l : s*(m+1) ≤ 2*A*m) (b : x*(m+1)^3 ≤ A) :
    (s+x)*(m+1+1) ≤ 2*A*(m+1) := by
  have t : (m+1+1)*(m+1) ≤ 2*(m+1)^3 := by nlinarith [Nat.zero_le (m^3)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m+1 by omega)
  calc
    _ = s*(m+1)*(m+1+1) + x*((m+1+1)*(m+1)) := by ring
    _ ≤ 2*A*m*(m+1+1) + x*(2*(m+1)^3) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ l) (Nat.mul_le_mul_left _ t)
    _ = 2*A*m*(m+1+1) + 2*(x*(m+1)^3) := by ring
    _ ≤ 2*A*m*(m+1+1) + 2*A := by omega
    _ = _ := by ring

variable {α : Type}
theorem weighted (h f : α → ℕ) (K M : ℕ) (S : Finset α)
    (bound : ∀ T ⊆ S, ∀ b : ℕ, (∀ i ∈ T, h i ≤ b) → T.card^3 ≤ K*b)
    (cost : ∀ i ∈ S, f i*h i ≤ M) :
    (∑ i ∈ S, f i)*(S.card+1) ≤ 2*(M*K)*S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨i,hi,m⟩ := exists_max_image S h ne
    have sub := erase_subset i S
    have prev := ih (S.erase i) (erase_ssubset hi)
      (fun T u => bound T (u.trans sub)) (fun j hj => cost j (sub hj))
    have k := bound S (Subset.refl _) (h i) m
    have r : f i*((S.erase i).card+1)^3 ≤ M*K := by
      rw [card_erase_add_one hi]
      calc
        _ ≤ f i*(K*h i) := Nat.mul_le_mul_left _ k
        _ = f i*h i*K := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (cost i hi)
    have y := telescope prev r
    rw [sum_erase_add _ _ hi,card_erase_add_one hi] at y
    exact y

theorem incidences (h f : α → ℕ) (K H : ℕ) (S : Finset α)
    (bound : ∀ T ⊆ S, ∀ b : ℕ, (∀ i ∈ T, h i ≤ b) → T.card^3 ≤ K*b)
    (lim : ∀ i ∈ S, h i ≤ 8*H^3)
    (cost : ∀ i ∈ S, f i*h i ≤ H^2+3*H*h i) :
    (∑ i ∈ S, f i) ≤ (2*K+3*(K+2))*H^2 := by
  let g := fun i => f i - 3*H
  have t := weighted h g K (H^2) S bound (fun i hi => by
    unfold g
    rw [Nat.sub_mul]
    have := cost i hi
    omega)
  have u : (∑ i ∈ S, g i) ≤ 2*(H^2*K) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card+1 by omega)
    exact t.trans (Nat.mul_le_mul_left _ (by omega))
  have n : S.card ≤ (K+2)*H := by
    have l := bound S (Subset.refl _) _ lim
    have m : 8*K ≤ (K+2)^3 := by nlinarith [Nat.zero_le (K^3)]
    by_contra! e
    have b := Nat.pow_lt_pow_left e (by decide : 3 ≠ 0)
    rw [mul_pow] at b
    exact (not_le.mpr b) (l.trans (by
      rw [← mul_assoc,mul_comm K 8]; exact Nat.mul_le_mul_right _ m))
  calc
    _ ≤ ∑ i ∈ S, (g i + 3*H) := sum_le_sum (fun i _ => by unfold g; omega)
    _ = (∑ i ∈ S, g i) + S.card*(3*H) := by rw [sum_add_distrib,sum_const,smul_eq_mul]
    _ ≤ 2*(H^2*K) + (K+2)*H*(3*H) := Nat.add_le_add u (Nat.mul_le_mul_right _ n)
    _ = _ := by ring
#print axioms incidences
end TraceSeven.Lattice
