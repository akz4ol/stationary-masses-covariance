import PlanePrimitive
open Polynomial Finset NormCount HeightCount
namespace TraceSeven.Lattice
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
abbrev Dot := ℕ × Pair
def cloud (H d a b : ℕ) := (box H ×ˢ square H).filter fun v =>
  valid (d,a,b,v.1) ∧ planeHit (d,a,b,v.1) v.2 H
variable {H d a b : ℕ}
theorem atNormal (p : 1 ≤ H) (nd : d ≠ 0) (S : Finset Dot) (n : Normal)
    (pr : prim n) (sub : S ⊆ cloud H d a b)
    (h : ∀ v ∈ S, touches (d,a,b,v.1) v.2 n) :
    S.card*ht n ≤ H^2+3*H*ht n := by
  rcases n with ⟨x,y,z⟩
  have m (v : Dot) (hv : v ∈ S) := mem_product.mp (mem_filter.mp (sub hv)).1
  apply heightCount S (fun v => v.2.1) (fun v => v.2.2) (fun v => (v.1:ℤ)) p pr
  · exact fun v hv => (mem_product.mp (m v hv).2).1
  · exact fun v hv => (mem_product.mp (m v hv).2).2
  · intro v hv
    have u := (mem_Icc.mp (m v hv).1).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i hi j hj
    have e := h i hi
    have f := h j hj
    simp only [touches,first,second,third,restMass] at e f
    apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 by exact_mod_cast nd)
    linear_combination e-f
  · intro i _ j _ l r t
    exact Prod.ext (by exact_mod_cast t) (Prod.ext l r)

theorem cloudBound {K : ℕ} (u : Uniform K) (p : 1 ≤ H) (nd : d ≠ 0) (a b : ℕ) :
    (cloud H d a b).card ≤ (2*K+3*(K+2))*H^2 := by
  let S := cloud H d a b
  rcases S.eq_empty_or_nonempty with h|⟨v,hv⟩
  · change S.card ≤ _
    simp [h]
  have mass : FixedMass.Mass (alpha (d,a,b,0)) (beta (d,a,b,0)) (gamma (d,a,b,0)) :=
    (mem_filter.mp hv).2.1.1
  have chooseN (i : Dot) : ∃ n, i ∈ S → belongs (d,a,b,0) n ∧ ht n ≤ 8*H^3 ∧
      touches (d,a,b,i.1) i.2 n := by
    by_cases hi : i ∈ S
    · obtain ⟨n,k,l,t⟩ := primitiveHit (mem_filter.mp hi).2.2
      exact ⟨n,fun _ => ⟨k,l,t⟩⟩
    exact ⟨(0,0,0),fun q => (hi q).elim⟩
  choose f hf using chooseN
  have m (n : Normal) (hn : n ∈ S.image f) : belongs (d,a,b,0) n ∧ ht n ≤ 8*H^3 := by
    obtain ⟨i,t,rfl⟩ := mem_image.mp hn
    exact ⟨(hf i t).1,(hf i t).2.1⟩
  change S.card ≤ _
  rw [card_eq_sum_card_fiberwise (f := f) (t := S.image f) (fun _ hi => mem_image_of_mem f hi)]
  apply incidences ht _ K H
  · intro T hT B hb
    exact u _ mass T B (fun n hn => ⟨(m n (hT hn)).1,hb n hn⟩)
  · exact fun n hn => (m n hn).2
  intro n hn
  apply atNormal p nd _ n (m n hn).1.1 (filter_subset _ S)
  intro i hi
  obtain ⟨l,rfl⟩ := mem_filter.mp hi
  exact (hf i l).2.2
#print axioms cloudBound
end
end TraceSeven.Lattice
