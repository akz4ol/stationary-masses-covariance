import ProjectSigns
open Polynomial Finset TraceSeven.Lattice
namespace TraceSeven.Projective
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {a b c : ℚ[X]}
theorem onCut {x y z : ℤ} {t s : ACQ} (h : Over (aeval t a) (aeval t b) (aeval t c) s x y z)
    {w : BasisIdx → ℚ} (e : ∑ i, w i*((term x y z i : ℤ):ℚ) = 0) :
    aeval t (cut a b c w) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 50 h.1)
  rw [mul_zero,cut,map_sum,mul_sum]
  have d := congrArg (algebraMap ℚ ACQ) e
  rw [map_sum,map_zero] at d
  refine Eq.trans (sum_congr rfl ?_) d
  intro i _
  simp only [term,map_mul,map_pow,aeval_C,map_intCast,Int.cast_mul,Int.cast_pow,h.2.1,
    h.2.2.1,h.2.2.2,mul_pow]
  have r := congrArg (fun k : ℕ => s^k) (sizeEq i)
  simp only [pow_add] at r
  rw [← r]
  ring

theorem sparseChart {I : Type} {S : Finset I} (h : Chart a b c) (x y z : I → ℤ)
    (inj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → z i = z j → i=j)
    (pr : ∀ i ∈ S, Primitive (x i) (y i) (z i))
    (pts : ∀ i ∈ S, Point a b c (x i) (y i) (z i)) : Sparse x y z S 700 := by
  intro w nw
  let P := cut a b c w
  let T := S.filter fun i => ∑ j, w j*((term (x i) (y i) (z i) j : ℤ):ℚ) = 0
  let U (t : P.rootSet ACQ) := S.filter fun i =>
    ∃ s, Over (aeval t.val a) (aeval t.val b) (aeval t.val c) s (x i) (y i) (z i)
  have sub : T ⊆ univ.biUnion U := by
    intro i hi
    obtain ⟨l,e⟩ := mem_filter.mp hi
    obtain ⟨t,s,r⟩ := pts i l
    have m : t ∈ P.rootSet ACQ := (mem_rootSet_of_ne (nonzeroCut h nw)).mpr
      (onCut (a := a) (b := b) (c := c) (t := t) (s := s) r e)
    exact mem_biUnion.mpr ⟨⟨t,m⟩,mem_univ _,mem_filter.mpr ⟨l,s,r⟩⟩
  have u (t : P.rootSet ACQ) (_ : t ∈ univ) : (U t).card ≤ 2 := by
    have l : U t ⊆ S := filter_subset _ _
    exact two (U t) x y z (fun i hi j hj => inj i (l hi) j (l hj)) (fun i hi => pr i (l hi))
      (a := aeval t.val a) (b := aeval t.val b) (c := aeval t.val c)
      (fun _ hi => (mem_filter.mp hi).2)
  have r : Fintype.card (P.rootSet ACQ) ≤ 350 := by
    rw [Set.fintypeCard_eq_ncard]
    exact (ncard_rootSet_le P ACQ).trans (sizeCut h w)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ u).trans
  rw [card_univ,smul_eq_mul]
  omega
#print axioms sparseChart
end
end TraceSeven.Projective
