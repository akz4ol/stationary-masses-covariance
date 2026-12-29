import ContactSample
import ContactInterpolation
open TraceSeven.Contact
namespace TraceSeven.Check
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
local instance prime37Table : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem scaleGood : denom nodes ≠ 0 := by decide +kernel
theorem interpolationTable :
    ∀ a b c d e f g : Bool, ∀ i : Fin 5,
    interp nodes vals ![a,b,c,d,e,f,g] (points i) =
      denom nodes * sample ![a,b,c,d,e,f,g] i := by
  decide +kernel

theorem interpSample (e : Bits) :
    (fun i => interp nodes vals e (points i)) = fun i => denom nodes * sample e i := by
  have t : ![e 0,e 1,e 2,e 3,e 4,e 5,e 6] = e := by funext i; fin_cases i <;> rfl
  rw [← t]
  exact funext (interpolationTable _ _ _ _ _ _ _)

theorem scaledTest (e : Bits) (n : ¬∀ i, e i = e 0) :
    Contact.obstruction av bv rv (fun i => interp nodes vals e (points i)) (denom nodes) ≠ 0 := by
  rw [interpSample,obstructionScale]
  exact mul_ne_zero (pow_ne_zero _ scaleGood) (testNonzero e n)
#print axioms scaledTest
end TraceSeven.Check
