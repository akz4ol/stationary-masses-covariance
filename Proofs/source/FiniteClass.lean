import PlaneIntersection
import Planar
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
structure LargeCurve (F : Bi) (d : ℕ) : Prop where
  irr : Irreducible ((rationalize F).map inc)
  high : 3 ≤ (rationalize F).natDegree
  size : ∀ i, ((rationalize F).coeff i).natDegree ≤ d

def bound (F : Bi) (d : ℕ) := ((rationalize F).natDegree + 2) * max d 23

theorem finiteClass {S : Type} [Fintype S] {p n d : ℕ} {F : Bi}
    (ok : LargeCurve F d) (x y : S → ℤ) (r s b : ℤ)
    (root : ∀ i, (line F (x i)).eval (y i) = 0)
    (same : ∀ i, (p:ℤ) ∣ x i - r)
    (start : ∀ i, y i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1)
    (hn : Nat.factorial 72 ≤ n) (hp : n^4 < p)
    (hx : ∀ i, |x i| ≤ (n:ℤ)^11) (hy : ∀ i, |y i| ≤ (n:ℤ)^11)
    (unique : ∀ i j, x i = x j → y i = y j → i = j) :
    Fintype.card S ≤ bound F d := by
  obtain ⟨c,hc,h⟩ := planeRelation F x y r s b root same start inv hn hp hx hy
  let G := resultant (rationalize F) (aux2 c)
  have nz : G ≠ 0 := coprimeCut ok.irr (lt_of_le_of_lt (aux2deg c) ok.high) (aux2ne hc)
  have size : G.natDegree ≤ bound F d := by
    apply (ySize _ _ (max d 23) (fun i => (ok.size i).trans (le_max_left _ _))
      (fun i => (aux2size c i).trans (le_max_right _ _))).trans
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (aux2deg c) _)
  have ev (i : S) : (x i:ℚ) ∈ G.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).mpr
    apply resultantRoot (y := y i) (by have := ok.high; omega)
    · have e : atPair (x i) (y i) F = 0 := by
        change eval₂ (evalRingHom (x i)) (y i) F = 0
        rw [← eval_map]; exact root i
      change ((ratPair (x i) (y i)).comp rationalize) F = 0
      rw [ratXY,RingHom.comp_apply,e,map_zero]
    · rw [aux2eval]; exact h i
  obtain ⟨U,w⟩ := graph 2 F x y s b root start inv
  have inj : Function.Injective (fun i => (x i:ℚ)) := by
    intro i j e
    have a : x i = x j := Int.cast_injective (α := ℚ) e
    apply unique i j a
    have t := w i
    rw [a] at t
    apply HeightCount.exactSmall (t.trans (w j).symm)
    have k : (2:ℤ) ≤ n := by exact_mod_cast (le_trans (show 2 ≤ Nat.factorial 72 by decide) hn)
    have q : (n:ℤ)^4 < p := by exact_mod_cast hp
    calc
      _ ≤ |y j| + |y i| := abs_sub _ _
      _ ≤ (n:ℤ)^11 + (n:ℤ)^11 := add_le_add (hy _) (hy _)
      _ ≤ ((n:ℤ)^4)^3 := by
        rw [← two_mul,← pow_mul,show 4*3=11+1 by decide,pow_succ' (n:ℤ) 11]
        exact mul_le_mul_of_nonneg_right k (by positivity)
      _ < _ := pow_lt_pow_left₀ q (by positivity) (by decide)
  have t : (univ : Finset S).card ≤ G.roots.toFinset.card :=
    Finset.card_le_card_of_injOn (fun i => (x i:ℚ)) (fun i _ => ev i) inj.injOn
  rw [card_univ] at t
  exact t.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans size))
end
end HeightDet
