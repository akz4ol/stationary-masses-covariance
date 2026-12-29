import ArcCost
import LineArc
import SpecialTotal
open Finset HeightDet NormCount
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
def alongArc (V : Finset Pair) (w : Arc) (n : ℕ) :=
  ∀ p ∈ V, ∃ j : ℤ, |j| ≤ 2*(n:ℤ)^11 ∧ w.atZ j = p
def paths (V : Finset Pair) (n : ℕ) :=
  (∃ w : Arc, w.a = 0 ∧ w.c = 0 ∧ (w.b ≠ 0 ∨ w.d ≠ 0) ∧
    |w.b| < (n:ℤ)^7 ∧ |w.d| < (n:ℤ)^7 ∧ alongArc V w n) ∨
  (∃ T : Finset Arc, T.card^4 ≤ arcRate 902*n ∧ (∀ w ∈ T, w.regular) ∧
    ∀ p ∈ V, ∃ w ∈ T, ∃ j : ℤ, |j| ≤ 2*(n:ℤ)^6 ∧ w.atZ j = p)

theorem linearWidth {u j p q B : ℤ} (a : |p| ≤ B) (b : |q| ≤ B)
    (e : q = p+u*j) (nz : u ≠ 0) : |j| ≤ 2*B := by
  have l : 1 ≤ |u| := abs_pos.mpr nz
  have d : q-p = u*j := by omega
  have r := abs_sub q p
  rw [d,abs_mul] at r
  exact (le_mul_of_one_le_left (abs_nonneg _) l).trans (r.trans (by omega))

theorem pathsOf {S : Finset Triple} {r : Patch} {F : Q2} {n : ℕ}
    (h : surviving S n r F) (richF : rich S n r F)
    (b : boxOK S n) (p : n^7 < r.1) (hn : 2 ≤ n) :
    paths (locus S r F) n := by
  let V := locus S r F
  have sn : V.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt richF.2)
    exact ⟨_,mem_image_of_mem (shrink r.1) hx⟩
  have box (q) (hq : q ∈ V) :
      |q.1| ≤ (n:ℤ)^11 ∧ |q.2| ≤ (n:ℤ)^11 ∧ ratPair q.1 q.2 F = 0 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    obtain ⟨x,y,z,t⟩ := b u (mem_filter.mp hu).1
    exact ⟨shrinkBound p x y,shrinkBound p z t,(mem_filter.mp hu).2.2⟩
  rcases h with ⟨l,a,w⟩|⟨f,k,t,o,v⟩
  · obtain ⟨u,v,z,x,y,s⟩ := shortLine a
    obtain ⟨m,hm⟩ := sn
    refine .inl ⟨⟨m.1,m.2,0,u,0,v⟩,rfl,rfl,z,x,y,fun q hq => ?_⟩
    obtain ⟨i,e,g⟩ := s m q (w _ (box m hm).2.2) (w _ (box q hq).2.2)
    refine ⟨i,?_,Prod.ext (by simp [Arc.atZ,e]) (by simp [Arc.atZ,g])⟩
    rcases z with z|z
    · exact linearWidth (box m hm).1 (box q hq).1 e z
    exact linearWidth (box m hm).2.1 (box q hq).2.1 g z
  exact .inr (arcSize o k hn t V sn (fun q hq =>
    ⟨(box q hq).1,(box q hq).2.1,v q hq⟩))

theorem SurfaceData.paths {k H E A D : ℕ} {g : Polynomial Grid} {i : Idx}
    {S : Finset Triple} {n : ℕ} {C : Finset Patch} (w : SurfaceData k H E A D g i S n C)
    (large : 2^18 ≤ H) {r : Patch} (hr : r ∈ C) {F : Q2} (h : surviving S n r F)
    (z : rich S n r F) : TraceSeven.paths (locus S r F) n := by
  have hn : 2 ≤ n := le_of_not_gt fun v =>
    (Nat.pow_lt_pow_left v (by decide : 18 ≠ 0)).not_ge (large.trans w.scale.1)
  apply pathsOf h z _ (w.cuts _ hr).2.1 hn
  intro u hu
  obtain ⟨a,b,c,d⟩ := w.ready.1 _ hu
  have t : (H:ℤ) ≤ (n:ℤ)^18 := by exact_mod_cast w.scale.1
  exact ⟨a,b.trans t,c,d.trans t⟩
#print axioms SurfaceData.paths
end
end TraceSeven
