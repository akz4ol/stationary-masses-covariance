import ContactAxis
open Polynomial FixedMass
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1800000
structure Regular (p q : ℚ[X]) : Prop where
  full : p.natDegree = 7
  other : q.natDegree = 7
  minor : p.coeff 6*q.coeff 7-p.coeff 7*q.coeff 6 ≠ 0
  cop : IsCoprime p q

theorem leadSize {p q : ℚ[X]} (h : Regular p q) (t : Axis) :
    6 ≤ (lead p q t).natDegree ∧ max (lead p q t).natDegree (side p q t).natDegree = 7 ∧
    IsCoprime (lead p q t) (side p q t) := by
  cases t with
  | none => exact ⟨by rw [lead,h.other]; decide,by rw [lead,side,h.full,h.other]; decide,h.cop.symm⟩
  | some k =>
    rw [lead,side,h.other]
    have d : (p+C k*q).natDegree ≤ 7 :=
      (natDegree_add_le _ _).trans (max_le h.full.le ((natDegree_C_mul_le _ _).trans h.other.le))
    refine ⟨?_,max_eq_right d,?_⟩
    · by_contra! z
      have a := coeff_eq_zero_of_natDegree_lt z
      have b := coeff_eq_zero_of_natDegree_lt (z.trans (by decide : 6 < 7))
      rw [coeff_add,coeff_C_mul] at a b
      apply h.minor
      linear_combination q.coeff 7*a-q.coeff 6*b
    obtain ⟨a,b,e⟩ := h.cop
    exact ⟨a,b-a*C k,by linear_combination e⟩

theorem frameAxis {i : Idx} (h : valid i) (r : Regular (U i) (V i)) (t : Axis) :
    Frame (lead (U i) (V i) t) (side (U i) (V i) t) (W i) := by
  obtain ⟨l,d,c⟩ := leadSize r t
  refine ⟨d,l,GenericSeven.degreeBound _,c,?_⟩
  intro x y z e
  have m : Mass (alpha i) (beta i) (gamma i) := h.1
  cases t with
  | none =>
    have b : row i y x z = 0 := by rw [rowAxis h none]; exact e
    obtain ⟨a,b',c⟩ := FixedMass.rank m y x z b
    exact ⟨b',a,c⟩
  | some k =>
    have b : row i x (y+k*x) z = 0 := by
      rw [rowAxis h (some k),left,right,add_sub_cancel_right]; exact e
    obtain ⟨a,b',c⟩ := FixedMass.rank m x (y+k*x) z b
    exact ⟨a,by simpa [a] using b',c⟩
#print axioms frameAxis
end
end TraceSeven.Contact
