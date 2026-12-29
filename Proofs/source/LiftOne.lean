import PathRecover
import LiftScale
open Polynomial Finset NormCount TraceSeven
namespace HeightDet.LiftWeight
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
def rate (L D A E : ℕ) :=
  (72*A+1)*(2^(72*A+1)*(L*((L+2)*max (2*D+2*D) (width (72*E)))))

theorem rateLe {U : Bi} {L k : ℕ} (l : U.natDegree ≤ L) (q : k ≤ 3) (D A E : ℕ) :
    pathCost U (2*D+2*D) (72*A) (72*E) k ≤ rate L D A E := by
  have z : (rationalize U).natDegree ≤ L := by
    rw [rationalMap]
    exact natDegree_map_le.trans l
  unfold pathCost liftedBound rate
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul l
    (Nat.mul_le_mul_right _ (Nat.add_le_add z (by omega)))))

def runs (w : Arc) (n e : ℕ) (u : Triple) :=
  ∃ j : ℤ, |j| ≤ 2*(n:ℤ)^e ∧ w.atZ j = u.1

def hit (P : Bi[X]) (w : Arc) (n e k : ℕ) (u : Triple) :=
  ∃ j : ℤ, |j| ≤ 2*(n:ℤ)^e ∧ w.atZ j = u.1 ∧
    marked (rationalize (restrictP P w)) k j u.2

theorem oneLift {P : Bi[X]} {L D H n m E A k e t : ℕ} {S T : Finset Triple}
    (ok : Admissible P D) (deg : P.natDegree ≤ L) (a : Ready P H E A S)
    (h : H ≤ n^18) (p : 2 ≤ m) (q : n ≤ m^4)
    (big : Nat.factorial (width (72*E)*k) ≤ m) (typ : mode k (4*e+1) t)
    (sub : T ⊆ S) {w : Arc} (onW : ∀ u ∈ T, runs w n e u)
    (good : ∀ u ∈ T, ¬hit P w n e k u) :
    T.card ≤ rate L D A E * m^t := by
  by_cases s : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp s]
  choose j b c using fun u : ↥T => onW u u.property
  let f (u : ↥T) := (j u,u.val.2)
  have inj : Function.Injective (fun u : ↥T => (f u).1) := by
    intro u v x
    change j u = j v at x
    exact Subtype.ext (a.2.1 (sub u.property) (sub v.property)
      ((c u).symm.trans ((congrArg w.atZ x).trans (c v))))
  let R := univ.image f
  have num : R.card = T.card := by
    rw [show R = univ.image f from rfl,card_image_of_injective _ (fun _ _ z => inj (congrArg Prod.fst z)),
      card_univ,Fintype.card_coe]
  let U := restrictP P w
  have ev (u : ↥T) : line U (j u) = fiber P u.val.1.1 u.val.1.2 := by
    rw [show U = restrictP P w from rfl,restrictEval,c u]
  have step (u : ↥T) : dy U (f u) = slope P u.val := by
    change (line U (j u)).derivative.eval u.val.2 = _
    rw [ev]; rfl
  obtain ⟨z,hz⟩ := s
  have sm := dataOf ok (j := j ⟨z,hz⟩) (z := z.2)
    (show dy U (f ⟨z,hz⟩) ≠ 0 from (step _).trans_ne (a.2.2.2 z (sub hz)).1)
  have l : U.natDegree ≤ L := natDegree_map_le.trans deg
  have v : k ≤ 3 := by rcases typ with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide
  rw [← num]
  refine le_trans (pathCount (A := 72*A) typ sm big R ?_ ?_ ?_)
    (Nat.mul_le_mul_right _ (rateLe l v D A E))
  · intro r hr
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    have g := a.2.2.1 _ (sub u.property)
    refine ⟨?_,paramSize p q (b u),g.2.2.2.trans (by exact_mod_cast modelScale h q E),
      (step u).trans_ne (a.2.2.2 _ (sub u.property)).1,
      fun z => good _ u.property ⟨j u,b u,c u,z⟩⟩
    change (line U (j u)).eval u.val.2 = 0
    rw [ev]; exact g.1
  · intro x hx y hy eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (inj eq)
  · intro r hr
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    have g := a.2.2.2 _ (sub u.property)
    change dy U (f u) ≠ 0 ∧ (dy U (f u)).natAbs ≤ _
    rw [step]
    exact ⟨g.1,g.2.trans (modelScale h q A)⟩
#print axioms oneLift
end
end HeightDet.LiftWeight
