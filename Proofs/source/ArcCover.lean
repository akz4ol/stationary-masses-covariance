import ArcWidth
import ParaClass
open Finset
namespace NormCount
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ}

theorem twoArcs {w : Arc} (h : w.regular) (hn : 1 ≤ n) :
    ∃ r : Bool → Arc, (∀ b, (r b).regular) ∧
    ∀ i, w.inside n i → ∃ b j, |j| ≤ 2*(n:ℤ)^6 ∧ (r b).atZ j = w.atZ i := by
  have step (b : Bool) : ∃ j, ∀ i, w.side i = b → w.inside n i → |i-j| ≤ 2*(n:ℤ)^6 := by
    by_cases e : ∃ j, w.side j = b ∧ w.inside n j
    · obtain ⟨j,r,t⟩ := e
      exact ⟨j,fun i s u => Arc.short h hn u t (s.trans r.symm)⟩
    exact ⟨0,fun i r t => (e ⟨i,r,t⟩).elim⟩
  choose j hj using step
  exact ⟨fun b => w.move (j b),fun b => Arc.moveReg h _,fun i hi =>
    ⟨w.side i,_,hj _ i rfl hi,Arc.atMove _ _ _⟩⟩

theorem arcCover {f : Form} (h : f.parabolic) (k : f.det ≠ 0)
    (hn : 1 ≤ n) (S : Finset Pair) (sn : S.Nonempty)
    (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11 ∧ f.on u) :
    ∃ T : Finset Arc, T.card ≤ f.modulus.natAbs.divisors.card * 2 ∧
      (∀ w ∈ T, w.regular) ∧
      ∀ p ∈ S, ∃ w ∈ T, ∃ j, |j| ≤ 2*(n:ℤ)^6 ∧ w.atZ j = p := by
  obtain ⟨z,hz⟩ := sn
  let V := S.image (f.label z)
  have sub : V ⊆ f.modulus.natAbs.divisors := by
    intro i hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    exact Form.labelDvd k h _ _
  have step (i : ↥V) : ∃ r : Bool → Arc, (∀ b, (r b).regular) ∧
      ∀ p ∈ S, f.label z p = i.val → ∃ b j, |j| ≤ 2*(n:ℤ)^6 ∧ (r b).atZ j = p := by
    obtain ⟨q,hq,e⟩ := mem_image.mp i.property
    obtain ⟨w,hw,v⟩ := Form.path k h (pts _ hz).2.2 (pts _ hq).2.2
    obtain ⟨r,u,t⟩ := twoArcs hw hn
    refine ⟨r,u,fun p hp a => ?_⟩
    obtain ⟨l,b⟩ := v p (pts _ hp).2.2 (e.trans a.symm)
    have inw : w.inside n l := by
      rw [Arc.inside,b]
      exact ⟨(pts _ hp).1,(pts _ hp).2.1⟩
    obtain ⟨j,m,rj,y⟩ := t l inw
    exact ⟨j,m,rj,y.trans b⟩
  choose r u a using step
  let c (i : ↥V × Bool) := r i.1 i.2
  refine ⟨univ.image c,card_image_le.trans ?_,?_,?_⟩
  · rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (card_le_card sub)
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact u _ _
  intro p hp
  let i : ↥V := ⟨_,mem_image_of_mem (f.label z) hp⟩
  obtain ⟨b,j,l,e⟩ := a i p hp rfl
  exact ⟨_,mem_image_of_mem c (mem_univ (i,b)),j,l,e⟩
#print axioms arcCover
end
end NormCount
