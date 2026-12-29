import ContactBundle
import ContactWitness
open Polynomial FixedMass TraceSeven.Contact
namespace TraceSeven.Check
noncomputable section
local instance prime37Boundary : Fact (Nat.Prime 37) := ⟨by decide⟩
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
theorem sampleP : p (15:K) 30 = P 15 30 30 1 0 0 := by
  unfold p; rw [show (1:K)-15-30 = 30 by decide +kernel]
theorem sampleQ : Contact.q (15:K) 30 = P 15 30 30 0 1 0 := by
  unfold Contact.q; rw [show (1:K)-15-30 = 30 by decide +kernel]
theorem sampleR : r (15:K) 30 = P 15 30 30 0 0 1 := by
  unfold r; rw [show (1:K)-15-30 = 30 by decide +kernel]
theorem boundaryNonzero {G : Param} (c : Cert Contact.pencil q₀ r₀ G) : boundary G ≠ 0 := by
  have d := productOfNodes scaleGood (fun i => (dataNodes.1 i).1) (smallP 1 0 0)
  have t := c (atSlope (15:K) 30 0) nodes
  rw [← coeff_map,pencilMap,qMap,rMap,map_zero,zero_mul,add_zero,sampleP,sampleQ,sampleR] at t
  have h : (P (15:K) 30 30 1 0 0).coeff 7 ≠ 0 := by
    rw [expansions.1,(top8 cp).1]; decide +kernel
  have e : atMass (15:K) 30 (boundary G) ≠ 0 := by
    rw [boundaryEval,bundleEval,sampleP,sampleQ,map_zero,zero_mul,add_zero]
    refine ⟨⟨⟨(t d).mpr ⟨h,sampleWitness⟩,h⟩,?_⟩,?_⟩
    · rw [expansions.2,(top8 cq).1]; decide +kernel
    rw [expansions.1,expansions.2,(top8 cp).1,(top8 cp).2,(top8 cq).1,(top8 cq).2]
    decide +kernel
  exact fun a => e (by rw [a,map_zero])
#print axioms boundaryNonzero
end
end TraceSeven.Check
