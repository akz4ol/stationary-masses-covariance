import RectEval
import SmallKernel
open Polynomial Finset
namespace HeightDet
noncomputable section
variable {a b d n : ℕ}
def slots (d : ℕ) := (d+1)*(d+1)
def coeffCost (d : ℕ) := 1+11*(d+d)*slots d

theorem slotBound (ha : a ≤ d) (hb : b ≤ d) : Fintype.card (Rect a b) ≤ slots d := by
  simp only [Rect,Fintype.card_prod,Fintype.card_fin,slots]
  gcongr

theorem powerBound {x : ℤ} (hx : |x| ≤ (n:ℤ)^11) (hn : 1 ≤ (n:ℤ)) {i : ℕ}
    (hi : i ≤ d) : |x^i| ≤ ((n:ℤ)^11)^d := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hx i).trans
    (pow_le_pow_right₀ (one_le_pow₀ hn) hi)

theorem fit {F : Q2} (h : Component F d) (hn : Nat.factorial (slots d) ≤ n)
    (S : Finset (ℤ × ℤ))
    (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11 ∧ ratPair u.1 u.2 F = 0) :
    ∃ w : Rect (exchange F).natDegree F.natDegree → ℤ, w ≠ 0 ∧
      (∀ i, |w i| ≤ (n:ℤ)^coeffCost d) ∧ ∀ u ∈ S, atPair u.1 u.2 (boxPoly w) = 0 := by
  let I := Rect (exchange F).natDegree F.natDegree
  let v (u : ↥S) : I → ℤ := rowAt u.val.1 u.val.2
  let B := (n:ℤ)^(11*(d+d))
  have pos : 1 ≤ (n:ℤ) := by exact_mod_cast (Nat.factorial_pos _).trans_le hn
  have p : 1 ≤ B := one_le_pow₀ pos
  have b : ∀ u i, |v u i| ≤ B := by
    intro u i
    obtain ⟨x,y,_⟩ := pts _ u.property
    unfold v rowAt B
    rw [abs_mul,pow_mul,pow_add]
    exact mul_le_mul (powerBound x pos ((Nat.le_of_lt_succ i.2.isLt).trans h.bounds.fst))
      (powerBound y pos ((Nat.le_of_lt_succ i.1.isLt).trans h.bounds.snd)) (abs_nonneg _)
      (by positivity)
  obtain ⟨w,nw,c,r⟩ := smallKernel v p b (readRect F) (readNonzero h.irr.ne_zero le_rfl le_rfl)
    (fun u => (readEval le_rfl le_rfl _ _).trans (pts _ u.property).2.2)
  refine ⟨w,nw,fun i => (c i).trans ?_,fun u hu => (boxEval _ _ _).trans (r ⟨u,hu⟩)⟩
  have t := slotBound h.bounds.fst h.bounds.snd
  have a : (Nat.factorial (Fintype.card I) : ℤ) ≤ n := by
    exact_mod_cast (Nat.factorial_le t).trans hn
  rw [coeffCost,pow_add,pow_one,pow_mul]
  exact mul_le_mul a (pow_le_pow_right₀ p t) (by positivity) (by positivity)
#print axioms fit
end
end HeightDet
