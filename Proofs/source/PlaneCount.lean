import PlaneBlocks
open Finset
namespace TraceSeven.Lattice
set_option maxHeartbeats 1800000
variable {α : Type} {H : ℕ} {a b c : ℤ}
theorem planeCount (S : Finset α) (x y z : α → ℤ) (p : 1 ≤ H)
    (pr : Primitive a b c) (nc : c ≠ 0)
    (hx : ∀ i ∈ S, x i ∈ interval H) (hy : ∀ i ∈ S, y i ∈ interval H)
    (eq : ∀ i ∈ S, ∀ j ∈ S, a*(x i-x j)+b*(y i-y j)+c*(z i-z j) = 0)
    (inj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → z i = z j → i = j) :
    S.card*c.natAbs ≤ H^2 + 3*H*c.natAbs := by
  obtain ⟨g,k,e,t⟩ := steps pr nc
  obtain ⟨ng,nk⟩ := mul_ne_zero_iff.mp (show g*k ≠ 0 by rw [e]; exact Int.natAbs_ne_zero.mpr nc)
  let f := fun i => (x i/(k:ℤ),y i/(g:ℤ))
  have sub : Set.MapsTo f S (interval (H/k) ×ˢ interval (H/g) : Finset _) := by
    intro i hi
    exact mem_product.mpr ⟨blockMem nk (hx i hi),blockMem ng (hy i hi)⟩
  have u : Set.InjOn f S := by
    intro i hi j hj l
    have h := eq i hi j hj
    obtain ⟨v,w⟩ := t _ _ _ h
    have dy := sameBlock w (congrArg Prod.snd l)
    have dx := sameBlock (v (sub_eq_zero.mpr dy)) (congrArg Prod.fst l)
    rw [dx,dy,sub_self,sub_self,mul_zero,mul_zero,add_zero,zero_add] at h
    exact inj i hi j hj dx dy (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nc))
  have bnd := card_le_card_of_injOn f sub u
  rw [card_product,intervalSize,intervalSize] at bnd
  rw [← e]
  exact (Nat.mul_le_mul_right _ bnd).trans (blockSize ng nk p)
#print axioms planeCount
end TraceSeven.Lattice
