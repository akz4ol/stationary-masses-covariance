import ProjectAvoid
open Polynomial Finset Sectional TraceSeven.Lattice
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2200000
variable {a b c : ℚ[X]} {I : Type} {S : Finset I} {x y z : I → ℤ} {B : ℕ}
structure Rows (a b c : ℚ[X]) (S : Finset I) (x y z : I → ℤ) (B : ℕ) : Prop where
  net : Net3 a b c
  free : Free a b c
  ha : a.natDegree ≤ 7
  hb : b.natDegree ≤ 7
  hc : c.natDegree ≤ 7
  inj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → z i = z j → i=j
  pr : ∀ i ∈ S, Primitive (x i) (y i) (z i)
  pts : ∀ i ∈ S, Point a b c (x i) (y i) (z i)
  hx : ∀ i ∈ S, |x i| ≤ (B:ℤ)
  hy : ∀ i ∈ S, |y i| ≤ (B:ℤ)
  hz : ∀ i ∈ S, |z i| ≤ (B:ℤ)

theorem Rows.rotate (h : Rows a b c S x y z B) : Rows b c a S y z x B := by
  refine ⟨rotate3 h.net,?_,h.hb,h.hc,h.ha,?_,?_,?_,h.hy,h.hz,h.hx⟩
  · intro t
    rcases h.free t with u|u|u
    · exact Or.inr (Or.inr u)
    · exact Or.inl u
    exact Or.inr (Or.inl u)
  · exact fun i hi j hj e f g => h.inj i hi j hj g e f
  · intro i hi
    obtain ⟨u,v,w,e⟩ := h.pr i hi
    exact ⟨v,w,u,by linear_combination e⟩
  intro i hi
  obtain ⟨t,s,n,u,v,w⟩ := h.pts i hi
  exact ⟨t,s,n,v,w,u⟩

theorem Rows.bound (h : Rows a b c S x y z B) (pos : 0 < B) (d : c.natDegree = 7) :
    S.card^3 ≤ uniformCost*B := by
  obtain ⟨k,l,m⟩ := adaptSeven h.ha h.hb d h.net h.free
  apply chartCount (S := S) m (fun i => x i+k*y i) y z pos
  · intro i hi j hj e f g
    apply h.inj i hi j hj _ f g
    simpa [f] using e
  · intro i hi
    obtain ⟨u,v,w,e⟩ := h.pr i hi
    exact ⟨u,v-k*u,w,by linear_combination e⟩
  · intro i hi
    obtain ⟨t,s,n,u,v,w⟩ := h.pts i hi
    refine ⟨t,s,n,?_,v,w⟩
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,u,v,map_add,map_mul,aeval_C,map_natCast]
    ring
  · intro i hi
    have a₁ := h.hx i hi
    have b₁ := h.hy i hi
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    have e : (k:ℤ)*|y i| ≤ 7*B := mul_le_mul (by omega) b₁ (abs_nonneg _) (by norm_num)
    omega
  · intro i hi; have := h.hy i hi; omega
  intro i hi; have := h.hz i hi; omega
#print axioms Rows.bound
end
end TraceSeven.Projective
