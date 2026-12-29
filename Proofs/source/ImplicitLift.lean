import LocalExpansion
import NewtonStep
open Polynomial Finset
namespace HeightDet
noncomputable section
variable {I : Type} {p : ℕ}

theorem implicitLift (m : ℕ) (P : Bi[X]) (x y z : I → ℤ) (s b : ℤ)
    (root : ∀ i, (P.map (atPair (p*x i) (p*y i))).eval (z i) = 0)
    (start : ∀ i, z i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((P.map (atPair (p*x i) (p*y i))).derivative.eval (z i) : ℤ) : ZMod p) = 1) :
    ∃ Q : Bi, ∀ i, z i ≡ atPair (p*x i) (p*y i) Q [ZMOD (p:ℤ)^(m+1)] := by
  induction m with
  | zero =>
    refine ⟨s, fun i => ?_⟩
    rw [map_intCast,Int.cast_id,pow_one]
    exact start i
  | succ m ih =>
    obtain ⟨Q,h⟩ := ih
    refine ⟨Q - b * P.eval Q, fun i => ?_⟩
    rw [map_sub,map_mul,map_intCast,Int.cast_id,← eval_map_apply]
    exact HeightCount.better _ _ _ _ (root i) (h i) (inv i)
end
end HeightDet
