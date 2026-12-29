import Rescale
open Finset
namespace HeightDet
noncomputable section
open scoped Classical

def collected (S : Finset Triple) (C : Finset Patch) (fs : Patch → Finset Bi) (n A : ℕ) :=
  C.biUnion fun g => (fs g).biUnion fun F => hits S g F n A

theorem aggregate {n d B L : ℕ} {S : Finset Triple} {C : Finset Patch} (A : ℕ)
    (fs : Patch → Finset Bi)
    (hn : Nat.factorial 72 ≤ n) (box : boxOK S n)
    (one : Set.InjOn Prod.fst (↑S : Set Triple))
    (num : C.card ≤ L*n^14) (hp : ∀ g ∈ C, n^7 < g.1)
    (components : ∀ g ∈ C, (fs g).card ≤ B ∧
      ∀ F ∈ fs g, LargeCurve F d ∧ F.natDegree ≤ d) :
    (collected S C fs n A).card ≤ L * B * Kcurve d A * n^18 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _g ∈ C, B*(Kcurve d A * n^4) := by
      apply sum_le_sum
      intro g hg
      apply card_biUnion_le.trans
      obtain ⟨m,z⟩ := components g hg
      apply (sum_le_card_nsmul _ _ (Kcurve d A * n^4) ?_).trans (Nat.mul_le_mul_right _ m)
      intro F hF
      exact hitCost A (z F hF).1 (z F hF).2 hn (hp g hg) box one
    _ ≤ (L*n^14) * (B*(Kcurve d A * n^4)) := by
      rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ num
    _ = _ := by ring
#print axioms aggregate

theorem chooseScale (H : ℕ) (pos : 0 < H) :
    ∃ n : ℕ, 0 < n ∧ H ≤ n^18 ∧ n^18 ≤ 2^18 * H := by
  have e : ∃ n : ℕ, H ≤ n^18 := ⟨H,Nat.le_self_pow (by decide) _⟩
  let n := Nat.find e
  have a : H ≤ n^18 := Nat.find_spec e
  have nz : n ≠ 0 := by intro z; simp [z] at a; omega
  refine ⟨n,Nat.pos_of_ne_zero nz,a,?_⟩
  by_cases t : n = 1
  · rw [t,one_pow]; exact Nat.mul_pos (by decide) pos
  have b : (n-1)^18 < H := lt_of_not_ge (Nat.find_min e (show n-1 < n by omega))
  calc
    n^18 ≤ (2*(n-1))^18 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ b.le
end
end HeightDet
