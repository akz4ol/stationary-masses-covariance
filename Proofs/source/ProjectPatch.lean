import ProjectCost
import CurvePrime
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2000000
variable {S : Type} {p n : ℕ}
structure PatchData (F : Bi) (a b c : S → ℤ) (p : ℕ) where
  x : S → ℤ
  y : S → ℤ
  r : ℤ
  s : ℤ
  t : ℤ
  coordX : ∀ i, a i ≡ x i*c i [ZMOD (p:ℤ)^316]
  coordY : ∀ i, b i ≡ y i*c i [ZMOD (p:ℤ)^316]
  root : ∀ i, (p:ℤ)^316 ∣ (line F (x i)).eval (y i)
  same : ∀ i, (p:ℤ) ∣ x i - r
  start : ∀ i, y i ≡ s [ZMOD p]
  inv : ∀ i, (t : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1

theorem patchRelation [Fintype S] {F : Bi} {a b c : S → ℤ} (D : PatchData F a b c p)
    (hn : Nat.factorial 315 ≤ n) (hp : n < p)
    (ha : ∀ i, |a i| ≤ (n:ℤ)^3) (hb : ∀ i, |b i| ≤ (n:ℤ)^3)
    (hc : ∀ i, |c i| ≤ (n:ℤ)^3) :
    ∃ w : BasisIdx → ℚ, w ≠ 0 ∧ ∀ i,
      ∑ j, w j * ((term (a i) (b i) (c i) j : ℤ) : ℚ) = 0 := by
  apply auxiliary (fun i => term (a i) (b i) (c i))
  intro f
  have t : Fintype.card BasisIdx = 315 := by simp [BasisIdx]
  refine projectDet (p := p) F (D.x ∘ f) (D.y ∘ f) (fun i => c (f i)^50) D.r D.s D.t
    (by rw [t]; exact fun i => D.root (f i))
    (fun i => D.same (f i)) (fun i => D.start (f i)) (fun i => D.inv (f i))
    test _ ?_ _ (fun i j => termBound (ha (f j)) (hb (f j)) (hc (f j)) i) (budget hn hp)
  intro i j
  rw [t]
  exact dvd_trans (pow_dvd_pow _ (by decide : 315 ≤ 316))
    (testApprox (D.coordX (f j)) (D.coordY (f j)) i)
#print axioms patchRelation
end
end TraceSeven.Projective
