import ValueTests
open Polynomial Sectional GenericSeven IntermediateField
namespace FixedMass
noncomputable section
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {a b c : K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem valueGroup (u : Mass a b c) {E : Type} [Field E] [Algebra (Fr K) E]
    {s : E} (h : aeval s (fixed a b c) = 0) :
    let m := aeval s (den (args a b c))
    let q := aeval s (num (args a b c)) / m
    m ≠ 0 ∧ (Fr K)⟮q⟯ = (Fr K)⟮s⟯ ∧ (minpoly (Fr K) q).natDegree = 7 ∧
    Nonempty ((minpoly (Fr K) q).Gal ≃* Equiv.Perm (Fin 7)) ∧
    q ∉ solvableByRad (Fr K) E := by
  have d := fixedDegree u
  have b0 : (den (args a b c)).eval 0 ≠ 0 :=
    denZero (u.map loc) _ _ _
  obtain ⟨n,m⟩ := six (args a b c)
  have nz : aeval s (den (args a b c)) ≠ 0 := by
    intro z
    have ih : IsIntegral (Fr K) s :=
      (show IsAlgebraic (Fr K) s from ⟨_,(geometric u).1.ne_zero,h⟩).isIntegral
    have e := (minpoly.irreducible ih).associated_of_dvd (geometric u).1 (minpoly.dvd _ _ h)
    have t := natDegree_le_of_dvd e.symm.dvd (minpoly.ne_zero ih)
    have l := natDegree_le_of_dvd (minpoly.dvd _ _ z)
      (show den (args a b c) ≠ 0 by intro w; exact b0 (by rw [w,eval_zero]))
    omega
  exact ⟨nz,transfer d (fixedSize u) n m (numOne u) (repeated _) b0 h
    (div_mul_cancel₀ _ nz).symm⟩
#print axioms valueGroup
end
end FixedMass
