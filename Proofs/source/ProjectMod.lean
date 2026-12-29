import ProjectPatch
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} {F : Bi} {p n : ℕ} [Fact p.Prime]
def Sparse (a b c : I → ℤ) (S : Finset I) (M : ℕ) :=
  ∀ w : BasisIdx → ℚ, w ≠ 0 →
    (S.filter fun i => ∑ j, w j * ((term (a i) (b i) (c i) j : ℤ) : ℚ) = 0).card ≤ M
def Fit (F : Bi) (p : ℕ) (a b c x y : ℤ) :=
  a ≡ x*c [ZMOD (p:ℤ)^316] ∧ b ≡ y*c [ZMOD (p:ℤ)^316] ∧
  (p:ℤ)^316 ∣ (line F x).eval y ∧ (dy F (x,y) : ZMod p) ≠ 0

theorem modCount {M : ℕ} {a b c : I → ℤ} {S : Finset I}
    (ok : Sparse a b c S M) (hn : Nat.factorial 315 ≤ n) (hp : n < p)
    (ha : ∀ i ∈ S, |a i| ≤ (n:ℤ)^3) (hb : ∀ i ∈ S, |b i| ≤ (n:ℤ)^3)
    (hc : ∀ i ∈ S, |c i| ≤ (n:ℤ)^3)
    (x y : I → ℤ) (good : ∀ i ∈ S, Fit F p (a i) (b i) (c i) (x i) (y i)) :
    S.card ≤ p * (F.natDegree * M) := by
  let Y (r : ZMod p) := (red F r).roots.toFinset
  let T (r s : ZMod p) := S.filter fun i => (x i:ZMod p) = r ∧ (y i:ZMod p) = s
  have sub : S ⊆ univ.biUnion fun r => (Y r).biUnion (T r) := by
    intro u hu
    have ne : red F (x u:ZMod p) ≠ 0 := by
      have z := (redSlope (p := p) (F := F) (x u,y u)).trans_ne (good u hu).2.2.2
      intro e
      simp [e] at z
    have e := eval_map_apply (Int.castRingHom (ZMod p)) (p := line F (x u)) (y u)
    rw [redLine] at e
    have t : (((line F (x u)).eval (y u) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ((dvd_pow_self _ (by decide : 316 ≠ 0)).trans (good u hu).2.2.1)
    exact mem_biUnion.mpr ⟨x u,mem_univ _,mem_biUnion.mpr
      ⟨y u,Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (e.trans t)),mem_filter.mpr ⟨hu,rfl,rfl⟩⟩⟩
  have sz (r s : ZMod p) : (T r s).card ≤ M := by
    have mem (u : ↥(T r s)) := mem_filter.mp u.property
    have g (u : ↥(T r s)) := good _ (mem u).1
    let l := (red F r).derivative.eval s
    have iv (u : ↥(T r s)) :
        ((l⁻¹.val:ℤ) : ZMod p) * (dy F (x u,y u) : ZMod p) = 1 := by
      have e : l = (dy F (x u,y u) : ZMod p) := by
        unfold l
        rw [← redSlope]
        simp only [(mem u).2.1,(mem u).2.2]
      rw [Int.cast_natCast,ZMod.natCast_zmod_val,e]
      exact inv_mul_cancel₀ (g u).2.2.2
    let D : PatchData F (fun u : ↥(T r s) => a u) (fun u => b u) (fun u => c u) p :=
      ⟨fun u => x u,fun u => y u,r.val,s.val,l⁻¹.val,
       fun u => (g u).1,fun u => (g u).2.1,fun u => (g u).2.2.1,
       fun u => residueDiv (mem u).2.1,
       fun u => Int.ModEq.symm (Int.modEq_iff_dvd.mpr (residueDiv (mem u).2.2)),iv⟩
    obtain ⟨w,nw,v⟩ := patchRelation D hn hp (fun u => ha _ (mem u).1)
      (fun u => hb _ (mem u).1) (fun u => hc _ (mem u).1)
    apply le_trans _ (ok w nw)
    exact card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,v ⟨i,hi⟩⟩)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r : ZMod p, F.natDegree * M := by
      apply sum_le_sum
      intro r _
      apply card_biUnion_le.trans
      have t : (Y r).card ≤ F.natDegree := (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans natDegree_map_le)
      exact (sum_le_card_nsmul _ _ _ (fun s _ => sz r s)).trans (Nat.mul_le_mul_right _ t)
    _ = _ := by simp [ZMod.card]
#print axioms modCount
end
end TraceSeven.Projective
