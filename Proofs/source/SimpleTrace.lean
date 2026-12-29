import TraceGeneric
open Polynomial Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

theorem simpleLabel {ι E : Type} [Field E] [DecidableEq ι] {T : Finset ι}
    {v : ι → E} {s t : ι} (a : s ∈ T) (b : t ∈ T)
    (d : (derivative (∏ i ∈ T, (X-C (v i)))).eval (v s) ≠ 0)
    (h : v s = v t) : s = t := by
  by_contra n
  apply d
  rw [← mul_prod_erase T _ a,derivative_mul,eval_add,eval_mul,eval_mul]
  have e : (∏ i ∈ T.erase s, (X-C (v i))).eval (v s) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm n,b⟩) (by simp [h])
  rw [e]
  simp

theorem unionSize {T : Finset (Finset Seven)} {k : ℕ}
    (h : ∀ s ∈ T, s.card = k) (all : ∀ i : Seven, ∃ s ∈ T, i ∈ s) :
    7 ≤ T.card*k := by
  have sub : (univ : Finset Seven) ⊆ T.biUnion id := by
    intro i _
    obtain ⟨s,a,b⟩ := all i
    exact mem_biUnion.mpr ⟨s,a,b⟩
  have c := (card_le_card sub).trans card_biUnion_le
  rw [card_univ,Fintype.card_fin] at c
  exact c.trans (sum_le_card_nsmul _ _ _ (fun s a => (h s a).le))

theorem relativeBound {E : Type} [Field E] {z : Seven → E} {k : ℕ} {Q : E[X]}
    (nz : Q ≠ 0)
    (all : ∀ i : Seven, ∃ s ∈ subsets k, i ∈ s ∧ Q.eval (value z s) = 0 ∧
      (derivative (∏ j ∈ subsets k, (X-C (value z j)))).eval (value z s) ≠ 0) :
    7 ≤ Q.natDegree*k := by
  let P : E[X] := ∏ j ∈ subsets k, (X-C (value z j))
  let T := (subsets k).filter fun s =>
    Q.eval (value z s) = 0 ∧ P.derivative.eval (value z s) ≠ 0
  have b : 7 ≤ T.card*k := by
    apply unionSize (fun s a => (member _ _).mp (mem_filter.mp a).1)
    intro i
    obtain ⟨s,a,b,c,d⟩ := all i
    exact ⟨s,mem_filter.mpr ⟨a,c,d⟩,b⟩
  apply b.trans
  apply Nat.mul_le_mul_right
  have h : T.card ≤ Q.roots.toFinset.card := by
    apply card_le_card_of_injOn (value z)
    · intro s hs
      exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (mem_filter.mp hs).2.1)
    intro s hs t ht eq
    exact simpleLabel (mem_filter.mp hs).1 (mem_filter.mp ht).1 (mem_filter.mp hs).2.2 eq
  exact h.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
#print axioms relativeBound
end
end TraceSeven
