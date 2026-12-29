import ContactSample
open Polynomial FixedMass
namespace TraceSeven.Check
local instance prime37 : Fact (Nat.Prime 37) := ⟨by decide⟩
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
theorem goodMass : Mass (15:K) 30 30 := by constructor <;> decide +kernel
def valueAt (x y z s : K) :=
  net 15 30 30 30 (30*s) (-(15+30*s)) (15*30+x) (15*30+y) (30*30+z)
theorem valueEq (x y z s : K) : (P 15 30 30 x y z).eval s = valueAt x y z s :=
  affine goodMass _ _ _ _
theorem dataNodes :
    (∀ i : Fin 7, (P 15 30 30 1 0 0).eval (nodes i) = 0 ∧
      (P 15 30 30 0 1 0).eval (nodes i) = vals i ∧ vals i ≠ 0) ∧
    (∀ i : Fin 5, (P 15 30 30 1 0 0).eval (points i) = av i ∧
      (P 15 30 30 0 1 0).eval (points i) = bv i ∧
      (P 15 30 30 0 0 1).eval (points i) = rv i) := by
  simp only [valueEq]
  decide +kernel
#print axioms dataNodes
end TraceSeven.Check
