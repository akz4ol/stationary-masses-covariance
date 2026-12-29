import Adapt
import LinearNet
open Polynomial Sectional GenericSeven
namespace FixedMass
variable {K : Type} [Field K] [CharZero K] {a b c : K}

theorem system (u : Mass a b c) :
    Net3 (P a b c 1 0 0) (P a b c 0 1 0) (P a b c 0 0 1) := by
  constructor
  · intro l i k e
    exact rank u l i k ((linearNet u l i k).trans e)
  · intro x h g v
    apply noCommon u x
    intro l i k
    rw [linearNet u]
    simp [h,g,v]

theorem basis [IsAlgClosed K] (u : Mass a b c) :
    ∃ f g k, Adapted f g k ∧ (∃ x y z, f = P a b c x y z) ∧
      (∃ x y z, g = P a b c x y z) ∧ (∃ x y z, k = P a b c x y z) := by
  obtain ⟨x,y,z,d⟩ := full u
  have s : span3 (P a b c 1 0 0) (P a b c 0 1 0) (P a b c 0 0 1) (P a b c x y z) :=
    ⟨x,y,z,linearNet u x y z⟩
  obtain ⟨f,g,k,m,i,j,l⟩ := adapt (system u) (degreeBound _) (degreeBound _)
    (degreeBound _) ⟨_,s,d⟩
  have bridge (p : K[X]) (hp : span3 (P a b c 1 0 0) (P a b c 0 1 0) (P a b c 0 0 1) p) :
      ∃ x y z, p = P a b c x y z := by
    obtain ⟨x,y,z,e⟩ := hp
    exact ⟨x,y,z,e.trans (linearNet u x y z).symm⟩
  exact ⟨f,g,k,m,bridge _ i,bridge _ j,bridge _ l⟩
end FixedMass
