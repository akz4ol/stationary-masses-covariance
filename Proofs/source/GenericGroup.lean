import Witness
import Maximal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
open Polynomial Module PhyLean.Reversible.InteriorExample
namespace GenericSeven
noncomputable section
set_option maxHeartbeats 2000000
abbrev K := FractionRing A
abbrev inc := algebraMap A K
def P := universal.map inc

theorem degree : P.natDegree = 7 := by
  obtain ⟨_,_,d,_⟩ := witness
  have hn : universal ≠ 0 := by intro h; simp [h] at d
  exact (natDegree_map_of_leadingCoeff_ne_zero inc
    ((map_ne_zero_iff inc (IsFractionRing.injective A K)).mpr (leadingCoeff_ne_zero.mpr hn))).trans d

theorem lower5040 : 5040 ≤ finrank K P.SplittingField := by
  obtain ⟨f,hf,_,h⟩ := witness
  let L := P.SplittingField
  rw [← sizeSpecial]
  refine lower K f universal hf L ?_ target h
  rw [IsScalarTower.algebraMap_eq A K L,← Polynomial.map_map]
  exact SplittingField.splits P

theorem genericS7 : Irreducible P ∧ P.natDegree = 7 ∧
    Nonempty (P.Gal ≃* Equiv.Perm (Fin 7)) :=
  ⟨irreducible P degree.le lower5040,degree,(maximal P degree.le lower5040).1⟩

theorem noSlopeRadicals {E : Type} [Field E] [Algebra K E] {x : E}
    (hx : aeval x P = 0) : x ∉ solvableByRad K E := by
  intro rad
  obtain ⟨hi,_,⟨iso⟩⟩ := genericS7
  have := isSolvable_gal_of_irreducible rad hi hx
  exact Equiv.Perm.not_isSolvable (Fin 7) (by simp; exact_mod_cast (by decide : 5 ≤ 7))
    (Group.isSolvable_of_surjective (f := iso.toMonoidHom) iso.surjective)
end
end GenericSeven
