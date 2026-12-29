import ProjectWeight
import ProjectLift
import ProjectSparse
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {I : Type} {S : Finset I} {a b c : I → ℤ} {M n : ℕ}
theorem Sparse.double (ok : Sparse a b c S M) (w : BasisIdx → ℤ) (h : w ≠ 0) :
    (S.filter fun i => c i*evalTest w (a i) (b i) (c i) = 0).card ≤ 2*M := by
  rw [two_mul]
  apply le_trans _ (Nat.add_le_add ok.denomBound (ok.testBound w h))
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨l,e⟩ := mem_filter.mp hi
  rcases mul_eq_zero.mp e with x|x
  · exact mem_union_left _ (mem_filter.mpr ⟨l,x⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨l,x⟩)

def factor (M E : ℕ) := 2*M+price (E+154)*(7*(2*M))
theorem fromEquation (ok : Sparse a b c S M) (hn : Nat.factorial 315 ≤ n)
    (ha : ∀ i ∈ S, |a i| ≤ (n:ℤ)^3) (hb : ∀ i ∈ S, |b i| ≤ (n:ℤ)^3)
    (hc : ∀ i ∈ S, |c i| ≤ (n:ℤ)^3) {w : FitIdx → ℤ} {E : ℕ}
    (nw : w ≠ 0) (hw : ∀ i, |w i| ≤ (n:ℤ)^E)
    (rel : ∀ i ∈ S, evalFit w (a i) (b i) (c i) = 0) : S.card ≤ factor M E*n := by
  have l : 315 ≤ n := (Nat.self_le_factorial _).trans hn
  have t : 2*M ≤ 2*M*n := Nat.le_mul_of_pos_right _ (by omega)
  rw [factor,add_mul]
  by_cases e : slope w = 0
  · have v : (S.filter fun i => c i*evalTest (flat w) (a i) (b i) (c i) = 0) = S := by
      apply filter_true_of_mem
      intro i hi
      rw [mul_comm,← flatValue e]; exact rel i hi
    have u := ok.double _ (flatNe nw e)
    rw [v] at u
    exact (u.trans t).trans (Nat.le_add_right _ _)
  have q : Sparse a b c S (2*M) := fun u r => (ok u r).trans (by omega)
  have k := primeBound (F := equation w) q hn ha hb hc (E+154)
    (fun i => c i*evalTest (slope w) (a i) (b i) (c i))
    (fun i hi => weightBound l hw (ha i hi) (hb i hi) (hc i hi)) (ok.double _ e)
    (fun i hi _ hp h => liftFit (rel i hi) hp h)
  apply k.trans
  apply Nat.add_le_add t
  rw [mul_right_comm (price _) (7*(2*M)) n]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (eqSize w))

theorem fromSparse {x y z : ℚ[X]} (hx : x.natDegree ≤ 7) (hy : y.natDegree ≤ 7)
    (hz : z.natDegree ≤ 7) (pts : ∀ i ∈ S, Point x y z (a i) (b i) (c i))
    (ok : Sparse a b c S M) (hn : Nat.factorial 360 ≤ n)
    (ha : ∀ i ∈ S, |a i| ≤ (n:ℤ)^3) (hb : ∀ i ∈ S, |b i| ≤ (n:ℤ)^3)
    (hc : ∀ i ∈ S, |c i| ≤ (n:ℤ)^3) : S.card ≤ factor M exponent*n := by
  obtain ⟨w,nw,hw,e⟩ := fitCurve hx hy hz pts hn ha hb hc
  exact fromEquation ok ((Nat.factorial_le (by decide : 315 ≤ 360)).trans hn) ha hb hc nw hw e
#print axioms fromSparse
end
end TraceSeven.Projective
