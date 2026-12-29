import ContactFamily
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2500000
def bundle (G : Param) : Param :=
  G * pencil.coeff 7 * q₀.coeff 7 * (p₀.coeff 6*q₀.coeff 7-p₀.coeff 7*q₀.coeff 6)
def boundary (G : Param) := (bundle G).coeff 0
variable {K : Type} [Field K]
theorem bundleEval (G : Param) (a b t : K) :
    atSlope a b t (bundle G) ≠ 0 ↔
      ((atSlope a b t G ≠ 0 ∧ (p a b + C t*q a b).coeff 7 ≠ 0) ∧
        (q a b).coeff 7 ≠ 0) ∧
      (p a b).coeff 6*(q a b).coeff 7-(p a b).coeff 7*(q a b).coeff 6 ≠ 0 := by
  have sub (x y : Param) : atSlope a b t (x-y) = atSlope a b t x-atSlope a b t y :=
    _root_.map_sub (atSlope a b t) x y
  simp only [bundle,map_mul,sub,← coeff_map,pMap,qMap,pencilMap,mul_ne_zero_iff]
theorem boundaryEval (G : Param) (a b : K) :
    atMass a b (boundary G) = atSlope a b 0 (bundle G) := by
  rw [specialise,boundary,← coeff_map,coeff_zero_eq_eval_zero]
theorem fullSize {u : K[X]} (h : u.natDegree ≤ 7) (n : u.coeff 7 ≠ 0) :
    u.natDegree = 7 :=
  le_antisymm h (le_of_not_gt fun e => n (coeff_eq_zero_of_natDegree_lt e))
theorem boundP (a b : K) : (p a b).natDegree ≤ 7 := GenericSeven.degreeBound _
theorem boundQ (a b : K) : (q a b).natDegree ≤ 7 := GenericSeven.degreeBound _
theorem boundLead (a b t : K) : (p a b + C t*q a b).natDegree ≤ 7 :=
  (natDegree_add_le _ _).trans (max_le (boundP a b)
    ((natDegree_C_mul_le _ _).trans (boundQ a b)))
#print axioms bundleEval
end
end TraceSeven.Contact
