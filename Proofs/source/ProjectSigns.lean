import ProjectCut
open Polynomial Finset TraceSeven.Lattice
namespace TraceSeven.Projective
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {x y z u v w : ℤ} {s t a b c : ACQ}
def Over (a b c s : ACQ) (x y z : ℤ) :=
  s ≠ 0 ∧ (x:ACQ) = s*a ∧ (y:ACQ) = s*b ∧ (z:ACQ) = s*c
theorem ratioInt (h : Over a b c s x y z) (k : Over a b c t u v w)
    (p : Primitive u v w) : ∃ j : ℤ, s/t = j := by
  obtain ⟨l,m,n,e⟩ := p
  have g : (u:ACQ)*l+(v:ACQ)*m+(w:ACQ)*n = 1 := by exact_mod_cast e
  refine ⟨x*l+y*m+z*n,?_⟩
  apply (div_eq_iff k.1).mpr
  push_cast
  rw [h.2.1,h.2.2.1,h.2.2.2]
  rw [k.2.1,k.2.2.1,k.2.2.2] at g
  linear_combination -s*g

theorem signs (h : Over a b c s x y z) (k : Over a b c t u v w)
    (p : Primitive x y z) (q : Primitive u v w) : s=t ∨ s= -t := by
  obtain ⟨j,e⟩ := ratioInt h k q
  obtain ⟨l,f⟩ := ratioInt k h p
  have g : j*l = 1 := by
    have d : (j:ACQ)*l=1 := by rw [← e,← f]; field_simp [h.1,k.1]
    exact_mod_cast d
  have a : j ∣ 1 := ⟨l,g.symm⟩
  have b := Int.le_of_dvd (by decide : (0:ℤ)<1) a
  have d := Int.le_of_dvd (by decide : (0:ℤ)<1) (neg_dvd.mpr a)
  have r : j ≠ 0 := by intro z; simp [z] at g
  rcases (show j=1 ∨ j= -1 by omega) with z|z
  · left; simpa [z] using (div_eq_iff k.1).mp e
  right; simpa [z] using (div_eq_iff k.1).mp e

theorem two {I : Type} (S : Finset I) (X Y Z : I → ℤ)
    (inj : ∀ i ∈ S, ∀ j ∈ S, X i = X j → Y i = Y j → Z i = Z j → i=j)
    (pr : ∀ i ∈ S, Primitive (X i) (Y i) (Z i))
    (h : ∀ i ∈ S, ∃ t, Over a b c t (X i) (Y i) (Z i)) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  choose! f hf using h
  have sub : S.image f ⊆ {f i,-f i} := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    simpa using signs (hf j hj) (hf i hi) (pr j hj) (pr i hi)
  have u : Set.InjOn f S := by
    intro j hj k hk e
    obtain ⟨_,x,y,z⟩ := hf j hj
    obtain ⟨_,r,s,t⟩ := hf k hk
    rw [e,← r] at x
    rw [e,← s] at y
    rw [e,← t] at z
    exact inj _ hj _ hk (by exact_mod_cast x) (by exact_mod_cast y) (by exact_mod_cast z)
  rw [← card_image_of_injOn u]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
#print axioms two
end
end TraceSeven.Projective
