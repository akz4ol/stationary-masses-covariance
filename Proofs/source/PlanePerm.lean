import PlaneHeight
open Finset
namespace TraceSeven.Lattice
set_option maxHeartbeats 1800000
variable {α : Type} {H : ℕ} {a b c : ℤ}
theorem heightCount (S : Finset α) (x y z : α → ℤ) (p : 1 ≤ H)
    (pr : Primitive a b c)
    (hx : ∀ i ∈ S, x i ∈ interval H) (hy : ∀ i ∈ S, y i ∈ interval H)
    (hz : ∀ i ∈ S, z i ∈ interval H)
    (eq : ∀ i ∈ S, ∀ j ∈ S, a*(x i-x j)+b*(y i-y j)+c*(z i-z j) = 0)
    (inj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → z i = z j → i = j) :
    S.card*ht (a,b,c) ≤ H^2 + 3*H*ht (a,b,c) := by
  have pos := pr.positive
  obtain ⟨u,v,w,e⟩ := pr
  have m : ht (a,b,c) = a.natAbs ∨ ht (a,b,c) = b.natAbs ∨ ht (a,b,c) = c.natAbs := by
    simp only [ht]; omega
  rcases m with h|h|h
  · rw [h] at pos ⊢
    exact planeCount S y z x p (a := b) (b := c) (c := a)
      ⟨v,w,u,by linear_combination e⟩ (by omega) hy hz
      (fun i hi j hj => by linear_combination eq i hi j hj)
      (fun i hi j hj Y Z X => inj i hi j hj X Y Z)
  · rw [h] at pos ⊢
    exact planeCount S z x y p (a := c) (b := a) (c := b)
      ⟨w,u,v,by linear_combination e⟩ (by omega) hz hx
      (fun i hi j hj => by linear_combination eq i hi j hj)
      (fun i hi j hj Z X Y => inj i hi j hj X Y Z)
  rw [h] at pos ⊢
  exact planeCount S x y z p (a := a) (b := b) (c := c)
    ⟨u,v,w,e⟩ (by omega) hx hy eq inj
#print axioms heightCount
end TraceSeven.Lattice
