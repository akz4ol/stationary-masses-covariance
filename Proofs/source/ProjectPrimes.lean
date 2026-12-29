import ProjectMod
import Primes
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {I : Type} {F : Bi} {n M : ℕ} {a b c : I → ℤ} {S : Finset I}

theorem Sparse.mono (ok : Sparse a b c S M) {T : Finset I} (l : T ⊆ S) : Sparse a b c T M :=
  fun w h => (card_le_card (filter_subset_filter _ l)).trans (ok w h)

def price (A : ℕ) := (A+1)*2^(A+1)
theorem primeBound (ok : Sparse a b c S M) (hn : Nat.factorial 315 ≤ n)
    (ha : ∀ i ∈ S, |a i| ≤ (n:ℤ)^3) (hb : ∀ i ∈ S, |b i| ≤ (n:ℤ)^3)
    (hc : ∀ i ∈ S, |c i| ≤ (n:ℤ)^3)
    (A : ℕ) (z : I → ℤ) (reg : ∀ i ∈ S, (z i).natAbs ≤ n^(A+1))
    (bad : (S.filter fun i => z i = 0).card ≤ M)
    (lift : ∀ i ∈ S, ∀ p : ℕ, p.Prime → (z i : ZMod p) ≠ 0 →
      ∃ x y, Fit F p (a i) (b i) (c i) x y) :
    S.card ≤ M + price A * n * (F.natDegree*M) := by
  obtain ⟨s,h,e⟩ := HeightCount.primes n (A+1) ((Nat.factorial_pos _).trans_le hn)
  let T (p : ℕ) := S.filter fun i => (z i : ZMod p) ≠ 0
  have sub : S ⊆ (S.filter fun i => z i = 0) ∪ s.biUnion T := by
    intro i hi
    by_cases b : z i = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,b⟩)
    obtain ⟨p,hp,t⟩ := HeightCount.avoid h e b (reg i hi)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,t⟩⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add bad
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ s, 2^(A+1)*n*(F.natDegree*M) := by
      apply sum_le_sum
      intro p hp
      have : Fact p.Prime := ⟨(e p hp).1⟩
      have fit (i : I) : ∃ x y, i ∈ T p → Fit F p (a i) (b i) (c i) x y := by
        by_cases m : i ∈ T p
        · obtain ⟨l,r⟩ := mem_filter.mp m
          obtain ⟨x,y,t⟩ := lift i l p (e p hp).1 r
          exact ⟨x,y,fun _ => t⟩
        exact ⟨0,0,fun w => (m w).elim⟩
      choose x y t using fit
      have l : T p ⊆ S := filter_subset _ _
      exact (modCount (ok.mono l) hn (e p hp).2.1
        (fun i m => ha i (l m)) (fun i m => hb i (l m)) (fun i m => hc i (l m))
        x y t).trans (Nat.mul_le_mul_right _ (e p hp).2.2)
    _ = _ := by rw [sum_const,h,smul_eq_mul,price]; ring
#print axioms primeBound
end
end TraceSeven.Projective
