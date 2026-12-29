import FiniteClass
import Tiles
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
variable {F : Bi} {n d p : ℕ} [Fact p.Prime]

def red (F : Bi) (x : ZMod p) := F.map (eval₂RingHom (Int.castRingHom (ZMod p)) x)
def dy (F : Bi) (u : ℤ × ℤ) := (line F u.1).derivative.eval u.2
def goodPoint (F : Bi) (n : ℕ) (u : ℤ × ℤ) :=
  (line F u.1).eval u.2 = 0 ∧ |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11

theorem redLine (x : ℤ) :
    (line F x).map (Int.castRingHom (ZMod p)) = red F (x:ZMod p) := by
  rw [line,Polynomial.map_map,red]
  congr 1
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  rw [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X,coe_evalRingHom,eval_X]
  rfl

theorem redSlope (u : ℤ × ℤ) :
    (red F (u.1:ZMod p)).derivative.eval (u.2:ZMod p) = (dy F u : ZMod p) := by
  rw [← redLine,derivative_map]
  exact eval_map_apply (Int.castRingHom (ZMod p)) u.2

theorem countMod (ok : LargeCurve F d) (hn : Nat.factorial 72 ≤ n) (hp : n^4 < p)
    (S : Finset (ℤ × ℤ)) (good : ∀ u ∈ S, goodPoint F n u)
    (nz : ∀ u ∈ S, (dy F u : ZMod p) ≠ 0) :
    S.card ≤ p * (F.natDegree * bound F d) := by
  let Y (r : ZMod p) := (red F r).roots.toFinset
  let T (r s : ZMod p) := S.filter fun u => (u.1:ZMod p) = r ∧ (u.2:ZMod p) = s
  have sub : S ⊆ univ.biUnion fun r => (Y r).biUnion (T r) := by
    intro u hu
    have ne : red F (u.1:ZMod p) ≠ 0 := by
      have z := (redSlope (p := p) (F := F) u).trans_ne (nz u hu)
      intro e
      simp [e] at z
    have e := eval_map_apply (Int.castRingHom (ZMod p)) (p := line F u.1) u.2
    rw [redLine,(good u hu).1,map_zero] at e
    exact mem_biUnion.mpr ⟨u.1,mem_univ _,mem_biUnion.mpr
      ⟨u.2,Multiset.mem_toFinset.mpr ((mem_roots ne).mpr e),mem_filter.mpr ⟨hu,rfl,rfl⟩⟩⟩
  have sz (r s : ZMod p) : (T r s).card ≤ bound F d := by
    have mem (u : ↥(T r s)) := mem_filter.mp u.property
    have g (u : ↥(T r s)) := good _ (mem u).1
    let a := (red F r).derivative.eval s
    rw [← Fintype.card_coe]
    refine finiteClass ok (fun u => u.val.1) (fun u => u.val.2) r.val s.val (a⁻¹.val:ℤ)
      (fun u => (g u).1) (fun u => residueDiv (mem u).2.1)
      (fun u => Int.ModEq.symm (Int.modEq_iff_dvd.mpr (residueDiv (mem u).2.2))) ?_
      hn hp (fun u => (g u).2.1) (fun u => (g u).2.2)
      (fun _ _ x y => Subtype.ext (Prod.ext x y))
    intro u
    have e : a = (dy F u.val : ZMod p) := by
      unfold a
      rw [← redSlope,(mem u).2.1,(mem u).2.2]
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,e]
    exact inv_mul_cancel₀ (nz _ (mem u).1)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ r : ZMod p, F.natDegree * bound F d := by
      apply sum_le_sum
      intro r _
      apply card_biUnion_le.trans
      have t : (Y r).card ≤ F.natDegree := (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans natDegree_map_le)
      exact (sum_le_card_nsmul _ _ _ (fun s _ => sz r s)).trans (Nat.mul_le_mul_right _ t)
    _ = _ := by simp [ZMod.card]
end
end HeightDet
