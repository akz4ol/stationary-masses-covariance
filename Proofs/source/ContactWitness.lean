import ContactCoeff
import ContactTable
import ContactProduct
open Polynomial FixedMass TraceSeven.Contact Finset
namespace TraceSeven.Check
local instance prime37Witness : Fact (Nat.Prime 37) := ⟨by decide⟩
set_option maxHeartbeats 1500000
theorem sampleWitness :
    witness (P (15:K) 30 30 1 0 0) (P 15 30 30 0 1 0) (P 15 30 30 0 0 1) nodes ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero scaleGood (prod_ne_zero_iff.mpr fun i _ =>
    (dataNodes.1 i).2.1.symm ▸ (dataNodes.1 i).2.2))
  apply prod_ne_zero_iff.mpr
  intro e he
  unfold atom
  change Contact.obstruction (fun i => (P 15 30 30 1 0 0).eval (points i))
    (fun i => (P 15 30 30 0 1 0).eval (points i))
    (fun i => (P 15 30 30 0 0 1).eval (points i))
    (fun i => interp nodes (fun j => (P 15 30 30 0 1 0).eval (nodes j)) e (points i))
    (denom nodes) ≠ 0
  simp only [fun i => (dataNodes.2 i).1,fun i => (dataNodes.2 i).2.1,
    fun i => (dataNodes.2 i).2.2,fun i => (dataNodes.1 i).2.1]
  exact scaledTest e (mem_filter.mp he).2
#print axioms sampleWitness
end TraceSeven.Check
