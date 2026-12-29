import GridTotal
import GridSize
open HeightCount HeightDet Finset Polynomial
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
def input (g : Grid[X]) (i : Idx) := g.map (plane i.1 i.2.1 i.2.2.1 i.2.2.2)

structure SurfaceData (k H E A D : ℕ) (g : Grid[X]) (i : Idx)
    (S : Finset Triple) (n : ℕ) (C : Finset Patch) : Prop where
  count : S.card = (dots k i).card
  ready : Ready (input g i) H E A S
  ok : Admissible (input g i) D
  scale : H ≤ n^18 ∧ n^18 ≤ 2^18*H
  num : C.card ≤ overhead A * Nat.choose 7 k * n^14
  cuts : ∀ r ∈ C, r.1.Prime ∧ n^7 < r.1 ∧ r.1 ≤ 2^(3*A+1)*n^7 ∧
    r.2.2 ≠ 0 ∧ LineBound r.2.2 ((Nat.choose 7 k + 6)*max D (cutoff E))
  cover : ∀ u ∈ S, ∃ r ∈ C, onCurve r.1 r.2 u
  bound : ∀ (B L M : ℕ) (fs : Patch → Finset Bi),
      (∀ r ∈ C, (fs r).card ≤ B ∧ ∀ F ∈ fs r, LargeCurve F L ∧ F.natDegree ≤ L) →
      S.card ≤ (S \ collected S C fs n M).card +
        (overhead A * Nat.choose 7 k * B * Kcurve L M * 2^18) * H

theorem surfaces {k : ℕ} (pos : 1 ≤ k) (small : k ≤ 3) :
    ∃ (g : Grid[X]) (E A D H₀ : ℕ), GridModel (family k) g ∧
      ∀ H ≥ H₀, ∀ i ∈ slices H, ∃ S n C, SurfaceData k H E A D g i S n C := by
  obtain ⟨g,D,h,ok⟩ := integralCover pos small
  obtain ⟨E,A,pr⟩ := prepare h
  let R := Nat.factorial (Fintype.card (Rows (cutoff E)))
  refine ⟨g,E,A,D,max 2 (max R ((Nat.factorial 72)^18)),h,?_⟩
  rintro H large ⟨d,a,b,t⟩ hi
  obtain ⟨m,r⟩ := mem_filter.mp hi
  obtain ⟨hd,hh⟩ := mem_product.mp m
  obtain ⟨ha,hb⟩ := mem_product.mp hh
  obtain ⟨hb,ht⟩ := mem_product.mp hb
  have nz := Nat.ne_of_gt (mem_Icc.mp hd).1
  have hs := max_le_iff.mp large
  obtain ⟨S,num,good⟩ := pr H hs.1 d a b t nz (mem_Icc.mp hd).2 (mem_Icc.mp ha).2
    (mem_Icc.mp hb).2 (mem_Icc.mp ht).2
  have v := ok d a b t nz _ r.1 r.2
  have l := max_le_iff.mp hs.2
  obtain ⟨n,C,x,y,c,w,f,z⟩ := surfaceBound v l.1 l.2 S good.2.2.1 good.2.2.2 good.1 good.2.1
  have dr := planeDegree (a := a) (b := b) (n := t) h nz
  have dp : (g.map (plane d a b t)).natDegree = Nat.choose 7 k := by
    rw [← dr,rat,(h.1.map _).natDegree_map]
  rw [dp] at c z
  rw [dr] at w
  exact ⟨S,n,C,num,good,v,⟨x,y⟩,c,w,f,z⟩
#print axioms surfaces
end
end TraceSeven
