import RectClass
import ManyCurve
import Tiles
open Polynomial Finset
namespace HeightDet.LiftWeight
noncomputable section
open scoped Classical
variable {F : Bi} {n d p k v t B : ℕ} [Fact p.Prime]

def pathPoint (F : Bi) (n v B k : ℕ) (u : ℤ × ℤ) :=
  (line F u.1).eval u.2 = 0 ∧ |u.1| ≤ (n:ℤ)^v ∧ |u.2| ≤ (n:ℤ)^B ∧ free F k u.1 u.2

theorem rectMod (m : mode k v t) (ok : LiftData F d) (hn : Nat.factorial (width B*k) ≤ n) (hp : n^t < p)
    (S : Finset (ℤ × ℤ)) (good : ∀ u ∈ S, pathPoint F n v B k u)
    (inj : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)))
    (nz : ∀ u ∈ S, (dy F u : ZMod p) ≠ 0) :
    S.card ≤ p * (F.natDegree * liftedBound F d B k) := by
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
  have sz (r s : ZMod p) : (T r s).card ≤ liftedBound F d B k := by
    have mem (u : ↥(T r s)) := mem_filter.mp u.property
    have g (u : ↥(T r s)) := good _ (mem u).1
    let a := (red F r).derivative.eval s
    rw [← Fintype.card_coe]
    refine rectClass m ok (fun u => u.val.1) (fun u => u.val.2) r.val s.val (a⁻¹.val:ℤ)
      (fun u => (g u).1) (fun u => residueDiv (mem u).2.1)
      (fun u => Int.ModEq.symm (Int.modEq_iff_dvd.mpr (residueDiv (mem u).2.2))) ?_
      hn hp (fun u => (g u).2.1) (fun u => (g u).2.2.1)
      (fun {i j} x => Subtype.ext (inj (mem i).1 (mem j).1 x)) (fun u => (g u).2.2.2)
    intro u
    have e : a = (dy F u.val : ZMod p) := by
      unfold a
      rw [← redSlope,(mem u).2.1,(mem u).2.2]
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,e]
    exact inv_mul_cancel₀ (nz _ (mem u).1)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ r : ZMod p, F.natDegree * liftedBound F d B k := by
      apply sum_le_sum
      intro r _
      apply card_biUnion_le.trans
      have t : (Y r).card ≤ F.natDegree := (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans natDegree_map_le)
      exact (sum_le_card_nsmul _ _ _ (fun s _ => sz r s)).trans (Nat.mul_le_mul_right _ t)
    _ = _ := by simp [ZMod.card]
def pathCost (F : Bi) (d A B k : ℕ) := (A+1) * (2^(A+1) * (F.natDegree * liftedBound F d B k))

theorem pathCount {F : Bi} {d n A : ℕ} (m : mode k v t) (ok : LiftData F d)
    (hn : Nat.factorial (width B*k) ≤ n)
    (S : Finset (ℤ × ℤ)) (good : ∀ u ∈ S, pathPoint F n v B k u)
    (inj : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)))
    (regular : ∀ u ∈ S, dy F u ≠ 0 ∧ (dy F u).natAbs ≤ n^A) :
    S.card ≤ pathCost F d A B k * n^t := by
  have pos := (Nat.factorial_pos _).trans_le hn
  obtain ⟨s,h,e⟩ := HeightCount.primes (n^t) (A+1) (by positivity)
  let T (p : ℕ) := S.filter fun u => (dy F u : ZMod p) ≠ 0
  have sub : S ⊆ s.biUnion T := by
    intro u hu
    have a : (dy F u).natAbs ≤ (n^t)^(A+1) := by
      rw [← pow_mul]
      exact (regular u hu).2.trans (Nat.pow_le_pow_right pos (by rcases m with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> omega))
    obtain ⟨p,hp,t⟩ := HeightCount.avoid h e (regular u hu).1 a
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,t⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ s, 2^(A+1)*n^t*(F.natDegree * liftedBound F d B k) := by
      apply sum_le_sum
      intro p hp
      have : Fact p.Prime := ⟨(e p hp).1⟩
      apply (rectMod m ok hn (e p hp).2.1 (T p)
        (fun u hu => good _ (mem_filter.mp hu).1) (fun {_} a {_} b => inj (mem_filter.mp a).1 (mem_filter.mp b).1)
        (fun u hu => (mem_filter.mp hu).2)).trans
      exact Nat.mul_le_mul_right _ (e p hp).2.2
    _ = _ := by rw [sum_const,h,smul_eq_mul,pathCost]; ring
#print axioms pathCount
end
end HeightDet.LiftWeight
