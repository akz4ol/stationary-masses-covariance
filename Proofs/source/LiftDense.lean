import LiftOne
open Polynomial Finset NormCount TraceSeven
namespace HeightDet.LiftWeight
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
def shape (n : ℕ) (r : Patch) (w : Arc) (k e t : ℕ) :=
  (k = 3 ∧ e = 11 ∧ t = 16 ∧ w.a = 0 ∧ w.c = 0 ∧ (w.b ≠ 0 ∨ w.d ≠ 0) ∧
    |w.b| < (n:ℤ)^7 ∧ |w.d| < (n:ℤ)^7 ∧ n^7 < r.1) ∨
  (k = 2 ∧ e = 6 ∧ t = 14 ∧ w.regular ∧ n^7 < r.1)

def crowd (S : Finset Triple) (r : Patch) (w : Arc) (n e : ℕ) :=
  S.filter fun u => onCurve r.1 r.2 u ∧ runs (expandArc r w) n e u

def markedCrowd (P : Bi[X]) (S : Finset Triple) (r : Patch) (w : Arc) (n e k : ℕ) :=
  (crowd S r w n e).filter (hit P (expandArc r w) n e k)

def dense (P : Bi[X]) (S : Finset Triple) (r : Patch) (n m : ℕ) (u : Triple) :=
  ∃ (w : Arc) (k e t : ℕ), shape n r w k e t ∧ u ∈ markedCrowd P S r w n e k ∧
    m^t < (markedCrowd P S r w n e k).card

theorem sparse {P : Bi[X]} {L D H n m E A k e t : ℕ} {S : Finset Triple}
    (ok : Admissible P D) (deg : P.natDegree ≤ L) (a : Ready P H E A S)
    (h : H ≤ n^18) (p : 2 ≤ m) (q : n ≤ m^4)
    (big : ∀ i ≤ 3, Nat.factorial (width (72*E)*i) ≤ m)
    {r : Patch} {w : Arc} (s : shape n r w k e t) :
    ((crowd S r w n e).filter fun u => ¬ dense P S r n m u).card ≤
      (rate L D A E+1)*m^t := by
  have typ : mode k (4*e+1) t ∧ k ≤ 3 := by
    rcases s with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩ <;> unfold mode <;> decide
  rw [Nat.add_mul,one_mul]
  let U := crowd S r w n e
  let V := U.filter fun u => ¬hit P (expandArc r w) n e k u
  let Z := markedCrowd P S r w n e k
  let W := Z.filter fun u => ¬dense P S r n m u
  have sub : (U.filter fun u => ¬dense P S r n m u) ⊆ V ∪ W := by
    intro u hu
    obtain ⟨o,d⟩ := mem_filter.mp hu
    by_cases l : hit P (expandArc r w) n e k u
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨o,l⟩,d⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨o,l⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact oneLift ok deg a h p q (big k typ.2) typ.1
      (fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).1)
      (w := expandArc r w) (fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).2.2)
      (fun _ hu => (mem_filter.mp hu).2)
  by_cases c : m^t < Z.card
  · have z : W = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨v,d⟩ := mem_filter.mp hu
      exact d ⟨w,k,e,t,s,v,c⟩
    rw [z,card_empty]; exact Nat.zero_le _
  exact (card_filter_le _ _).trans (le_of_not_gt c)

theorem pathNumber {a n m c : ℕ} (h : a^4 ≤ c*n) (p : n ≤ m^4) :
    a ≤ (c+1)*m := by
  apply le_of_not_gt
  intro z
  have g := Nat.pow_lt_pow_left z (by decide : 4 ≠ 0)
  rw [mul_pow] at g
  exact g.not_ge (h.trans (Nat.mul_le_mul
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)) p))
#print axioms sparse
end
end HeightDet.LiftWeight
