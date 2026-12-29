import Compare
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
open Polynomial IntermediateField Module
namespace Sectional

theorem smaller {F B : Type} [Field F] [CharZero F] [Field B] (i : F →+* B)
    (p : F[X]) : finrank B (p.map i).SplittingField ≤ finrank F p.SplittingField := by
  let := i.toAlgebra
  let E := AlgebraicClosure B
  let j : p.SplittingField →ₐ[F] E := IsAlgClosed.lift
  obtain ⟨x,hx⟩ := Field.exists_primitive_element F p.SplittingField
  let A := B⟮j x⟯
  have bound : (⊤ : IntermediateField F p.SplittingField) ≤
      (A.restrictScalars F).comap j := by
    rw [← hx,adjoin_simple_le_iff]
    exact mem_adjoin_simple_self B (j x)
  let z : p.SplittingField →+* A :=
    (j.codRestrict (A.restrictScalars F).toSubalgebra
      (fun y => bound (show y ∈ (⊤ : IntermediateField F p.SplittingField) from trivial))).toRingHom
  have eq : z.comp (algebraMap F p.SplittingField) = (algebraMap B A).comp i := by
    apply RingHom.ext
    intro t
    apply Subtype.ext
    exact j.commutes t
  have sp := (SplittingField.splits p).map z
  rw [Polynomial.map_map,eq,← Polynomial.map_map] at sp
  let f := SplittingField.lift (p.map i) sp
  have hi : IsIntegral F (j x) := (Algebra.IsIntegral.isIntegral x).map j
  have hb : IsIntegral B (j x) := hi.tower_top
  have : FiniteDimensional B A := adjoin.finiteDimensional hb
  apply (LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective).trans
  change finrank B B⟮j x⟯ ≤ _
  rw [adjoin.finrank hb,← IntermediateField.finrank_top',← hx,
    adjoin.finrank (Algebra.IsIntegral.isIntegral x),← minpoly.algHom_eq j j.injective]
  simpa only [natDegree_map] using natDegree_le_of_dvd
    (minpoly.dvd_map_of_isScalarTower F B (j x)) ((minpoly.monic hi).map _).ne_zero
end Sectional
