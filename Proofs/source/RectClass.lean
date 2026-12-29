import LiftTarget
import WeightedLift
import FiniteClass
import CurveSize
open Polynomial Finset
namespace HeightDet.LiftWeight
noncomputable section

variable {W k : ℕ}
def rectAux (c : Rect W k → ℚ) : Q2 :=
  ∑ i, C (C (c i) * X^i.1.val) * X^i.2.val

theorem coeffRectAux (c : Rect W k → ℚ) (i : Rect W k) :
    ((rectAux c).coeff i.2.val).coeff i.1.val = c i := by
  rw [rectAux,finsetSum_coeff,finsetSum_coeff,sum_eq_single i]
  · simp only [coeff_C_mul_X_pow,if_true]
  · intro j _ ne
    rw [coeff_C_mul_X_pow]
    split
    · next e =>
        rw [coeff_C_mul_X_pow,if_neg (fun h => ne (Prod.ext (Fin.ext h) (Fin.ext e)).symm)]
    · simp
  · simp

theorem rectAuxne {c : Rect W k → ℚ} (hc : c ≠ 0) : rectAux c ≠ 0 := by
  intro e
  apply hc
  funext i
  rw [← coeffRectAux c i,e]
  simp

theorem rectAuxdeg (c : Rect W k → ℚ) : (rectAux c).natDegree ≤ k-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
    (by omega))

theorem rectAuxsize (c : Rect W k → ℚ) (k : ℕ) : ((rectAux c).coeff k).natDegree ≤ W := by
  rw [rectAux,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [coeff_C_mul_X_pow]
  split
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
      (i.1.isLt.le))
  · simp

theorem rectAuxeval (c : Rect W k → ℚ) (x y : ℤ) :
    ratPair x y (rectAux c) = ∑ i, c i * (sample x y i : ℚ) := by
  rw [rectAux,map_sum]
  apply sum_congr rfl
  intro i _
  have a (q : ℚ[X]) : ratPair x y (C q) = q.eval (x:ℚ) := eval₂_C _ _
  have b : ratPair x y X = (y:ℚ) := eval₂_X _ _
  rw [map_mul,a,map_pow,b,eval_mul,eval_C,eval_pow,eval_X,sample]
  push_cast
  ring


def liftedBound (F : Bi) (d B k : ℕ) :=
  ((rationalize F).natDegree + (k-1)) * max d (width B)
open scoped Classical
theorem rectClass {S : Type} [Fintype S] {p n d B u t : ℕ} {F : Bi}
    (m : mode k u t) (ok : LiftData F d) (x y : S → ℤ) (r s b : ℤ)
    (root : ∀ i, (line F (x i)).eval (y i) = 0)
    (same : ∀ i, (p:ℤ) ∣ x i - r)
    (start : ∀ i, y i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1)
    (hn : Nat.factorial (width B*k) ≤ n) (hp : n^t < p)
    (hx : ∀ i, |x i| ≤ (n:ℤ)^u) (hy : ∀ i, |y i| ≤ (n:ℤ)^B)
    (unique : Function.Injective x) (fr : ∀ i, free F k (x i) (y i)) :
    Fintype.card S ≤ liftedBound F d B k := by
  obtain ⟨c,hc,h⟩ := rectRelation m F x y r s b root same start inv hn hp hx hy
  obtain ⟨V,v,z,w,evV⟩ := target ok k
  let G := resultant V (rectAux c)
  have nz : G ≠ 0 := v _ (rectAuxne hc) (by
    have := rectAuxdeg c
    rcases m with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega)
  have size : G.natDegree ≤ liftedBound F d B k := by
    apply (ySize _ _ (max d (width B)) (fun i => (w i).trans (le_max_left _ _))
      (fun i => (rectAuxsize c i).trans (le_max_right _ _))).trans
    exact Nat.mul_le_mul_right _ (Nat.add_le_add z (rectAuxdeg c))
  have ev (i : S) : (x i:ℚ) ∈ G.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).mpr
    obtain ⟨a,b⟩ := evV _ _ (root i) (fr i)
    exact resultantRoot a b ((rectAuxeval c _ _).trans (h i))
  have inj : Function.Injective (fun i => (x i:ℚ)) := by
    intro i j e
    exact unique (Int.cast_injective (α := ℚ) e)
  have t : (univ : Finset S).card ≤ G.roots.toFinset.card :=
    Finset.card_le_card_of_injOn (fun i => (x i:ℚ)) (fun i _ => ev i) inj.injOn
  rw [card_univ] at t
  exact t.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans size))
#print axioms rectClass
end
end HeightDet.LiftWeight
