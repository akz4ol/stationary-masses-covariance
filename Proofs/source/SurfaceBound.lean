import Aggregate
open Finset Polynomial
namespace HeightDet
noncomputable section
open scoped Classical

def gridOK (S : Finset Triple) (H : ℕ) :=
  ∀ u ∈ S, 0 ≤ u.1.1 ∧ u.1.1 ≤ H ∧ 0 ≤ u.1.2 ∧ u.1.2 ≤ H

theorem surfaceBound {H E A d : ℕ} {P : Bi[X]}
    (ok : Admissible P d)
    (large : Nat.factorial (Fintype.card (Rows (cutoff E))) ≤ H)
    (threshold : (Nat.factorial 72)^18 ≤ H)
    (S : Finset Triple) (good : ∀ u ∈ S, eligible P H E u)
    (regular : ∀ u ∈ S, slope P u ≠ 0 ∧ (slope P u).natAbs ≤ H^A)
    (box : gridOK S H) (one : Set.InjOn Prod.fst (↑S : Set Triple)) :
    ∃ (n : ℕ) (C : Finset Patch), H ≤ n^18 ∧ n^18 ≤ 2^18*H ∧
      C.card ≤ overhead A * P.natDegree * n^14 ∧
      (∀ g ∈ C, g.1.Prime ∧ n^7 < g.1 ∧ g.1 ≤ 2^(3*A+1)*n^7 ∧
        g.2.2 ≠ 0 ∧ LineBound g.2.2 (((rat P).natDegree+6)*max d (cutoff E))) ∧
      (∀ u ∈ S, ∃ g ∈ C, onCurve g.1 g.2 u) ∧
      ∀ (B D M : ℕ) (fs : Patch → Finset Bi),
      (∀ g ∈ C, (fs g).card ≤ B ∧ ∀ F ∈ fs g, LargeCurve F D ∧ F.natDegree ≤ D) →
      S.card ≤ (S \ collected S C fs n M).card +
        (overhead A * P.natDegree * B * Kcurve D M * 2^18) * H := by
  obtain ⟨n,pos,h,t⟩ := chooseScale H ((Nat.factorial_pos _).trans_le large)
  have hn : Nat.factorial 72 ≤ n := le_of_not_gt fun e =>
    (Nat.pow_lt_pow_left e (by decide : 18 ≠ 0)).not_ge (threshold.trans h)
  obtain ⟨C,num,cg,full⟩ := allSimple ok pos h large S good regular
  refine ⟨n,C,h,t,num,cg,full,?_⟩
  intro B D M fs small
  have b : boxOK S n := by
    have v : (H:ℤ) ≤ (n:ℤ)^18 := by exact_mod_cast h
    intro u hu
    obtain ⟨x,y,z,w⟩ := box _ hu
    exact ⟨x,y.trans v,z,w.trans v⟩
  have w := aggregate M fs hn b one num (fun g hg => (cg g hg).2.1) small
  have a := w.trans (Nat.mul_le_mul_left _ t)
  rw [← mul_assoc] at a
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left a _)
#print axioms surfaceBound
end
end HeightDet
