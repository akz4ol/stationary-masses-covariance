import ContactBundle
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {G : Param} {a b t : ℚ}
theorem safeSlope (c : Cert pencil q₀ r₀ G) (n : atSlope a b t (bundle G) ≠ 0) :
    IsCoprime (p a b + C t*q a b) (q a b) ∧
    (Frame (p a b + C t*q a b) (q a b) (r a b) →
      ∀ D y, ¬ solves (p a b + C t*q a b) (q a b) (r a b) D y) := by
  have h := ((bundleEval _ _ _ _).mp n).1.1
  have d := fullSize (boundLead a b t) h.2
  have u := c.safe (atSlope a b t) (by rw [pencilMap]; exact d) h.1
  rw [pencilMap,qMap,rMap] at u
  exact u
theorem massRegular (c : Cert pencil q₀ r₀ G) (n : atMass a b (boundary G) ≠ 0) :
    Regular (p a b) (q a b) := by
  rw [boundaryEval] at n
  have h := (bundleEval _ _ _ _).mp n
  have t := (safeSlope c n).1
  rw [map_zero,zero_mul,add_zero] at h t
  exact ⟨fullSize (boundP _ _) h.1.1.2,fullSize (boundQ _ _) h.1.2,h.2,t⟩
theorem goodSlice {i : Idx} {H : ℕ} (hi : i ∈ slices H) (c : Cert pencil q₀ r₀ G)
    (n : atMass (alpha i) (beta i) (boundary G) ≠ 0) :
    (parabolas H i).card ≤ ((bundle G).natDegree + 1)*(128*((H+1)*2)) := by
  let P := (bundle G).map (atMass (alpha i) (beta i))
  have nz : P ≠ 0 := by
    intro h
    apply n
    rw [boundary,← coeff_map]
    change P.coeff 0 = 0
    rw [h,coeff_zero]
  have reg : Regular (U i) (V i) := massRegular c n
  apply (sliceBound hi reg P.roots.toFinset ?_).trans
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)) _)
  rintro x y ⟨D,hD⟩
  apply Multiset.mem_toFinset.mpr
  rw [mem_roots nz,IsRoot.def]
  by_contra e
  have l : atSlope (alpha i) (beta i) x (bundle G) ≠ 0 := by rw [specialise]; exact e
  exact (safeSlope c l).2 (frameAxis (mem_filter.mp hi).2 reg (some x)) D y hD
#print axioms goodSlice
end
end TraceSeven.Contact
