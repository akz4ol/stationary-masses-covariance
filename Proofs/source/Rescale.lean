import CriticalCost
import ManyPrimes
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical

def shrink (p : ℕ) (u : Triple) : ℤ × ℤ := (u.1.1 / p, u.1.2 / p)

theorem shrinkBound {x : ℤ} {n p : ℕ} (hp : n^7 < p) (hx : 0 ≤ x) (up : x ≤ (n:ℤ)^18) :
    |x / (p:ℤ)| ≤ (n:ℤ)^11 := by
  have pos : 0 < (p:ℤ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  rw [abs_of_nonneg (Int.ediv_nonneg hx pos.le)]
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ x := Int.ediv_mul_le _ pos.ne'
    _ ≤ (n:ℤ)^18 := up
    _ = (n:ℤ)^11 * (n:ℤ)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.le) (by positivity)

theorem restore {p : ℕ} {x y : ℤ} (r : (x:ZMod p) = y)
    (q : x/(p:ℤ) = y/(p:ℤ)) : x = y := by
  have a := (ZMod.intCast_eq_intCast_iff x y p).mp r
  have e : x % (p:ℤ) = y % (p:ℤ) := a
  exact (Int.emod_add_mul_ediv x p).symm.trans (by rw [e,q,Int.emod_add_mul_ediv])

theorem shrinkInj {g : Patch} {u v : Triple} (hu : onCurve g.1 g.2 u)
    (hv : onCurve g.1 g.2 v) (e : shrink g.1 u = shrink g.1 v) : u.1 = v.1 := by
  have r := hu.1.trans hv.1.symm
  exact Prod.ext (restore (congrArg (fun t => t.1.1) r) (congrArg Prod.fst e))
    (restore (congrArg (fun t => t.1.2) r) (congrArg Prod.snd e))

def Kcurve (d A : ℕ) :=
  (A+1) * (2^(A+1) * (d * ((d + 2) * max d 23))) + (d+d)*d*d

theorem uniformCost {F : Bi} {d : ℕ} (h : F.natDegree ≤ d) (A : ℕ) :
    curveCost F d A + criticalCost F d ≤ Kcurve d A := by
  have a : (rationalize F).natDegree ≤ d := by
    have e : rationalize = Polynomial.mapRingHom
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
      apply bindUnique
      · rw [rationalize,bindX]; simp
      · rw [rationalize,bindY]; simp
    rw [e]; exact natDegree_map_le.trans h
  have b : (rationalize F).derivative.natDegree ≤ d :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans a)
  unfold curveCost criticalCost Kcurve bound
  gcongr

def hits (S : Finset Triple) (g : Patch) (F : Bi) (n A : ℕ) :=
  S.filter fun u => onCurve g.1 g.2 u ∧
    (line F (shrink g.1 u).1).eval (shrink g.1 u).2 = 0 ∧
    line F (shrink g.1 u).1 ≠ 0 ∧ (dy F (shrink g.1 u)).natAbs ≤ n^A

def boxOK (S : Finset Triple) (n : ℕ) :=
  ∀ u ∈ S, 0 ≤ u.1.1 ∧ u.1.1 ≤ (n:ℤ)^18 ∧ 0 ≤ u.1.2 ∧ u.1.2 ≤ (n:ℤ)^18

theorem hitCost {n d : ℕ} {F : Bi} {S : Finset Triple} {g : Patch} (A : ℕ)
    (ok : LargeCurve F d) (deg : F.natDegree ≤ d)
    (hn : Nat.factorial 72 ≤ n) (hp : n^7 < g.1) (box : boxOK S n)
    (one : Set.InjOn Prod.fst (↑S : Set Triple)) :
    (hits S g F n A).card ≤ Kcurve d A * n^4 := by
  let T := hits S g F n A
  have sub (u) (hu : u ∈ T) := mem_filter.mp hu
  have inj : Set.InjOn (shrink g.1) (↑T : Set Triple) := by
    intro u hu v hv e
    exact one (sub u hu).1 (sub v hv).1 (shrinkInj (g := g) (sub u hu).2.1 (sub v hv).2.1 e)
  change T.card ≤ _
  rw [← card_image_of_injOn inj]
  apply le_trans _ (Nat.mul_le_mul_right _ (uniformCost deg A))
  apply curveCount ok hn
  · intro v hv
    obtain ⟨u,h,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b,c,e⟩ := box u (sub u h).1
    exact ⟨(sub u h).2.2.1,shrinkBound hp a b,shrinkBound hp c e⟩
  · intro v hv
    obtain ⟨u,h,rfl⟩ := mem_image.mp hv
    exact (sub u h).2.2.2.1
  · intro v hv
    obtain ⟨u,h,rfl⟩ := mem_image.mp hv
    exact (sub u h).2.2.2.2
end
end HeightDet
