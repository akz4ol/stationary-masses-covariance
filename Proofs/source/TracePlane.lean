import TraceFamily
import FixedChart
open Polynomial Sectional FixedMass Module
namespace TraceSeven
noncomputable section
variable {B : Type} [Field B] [CharZero B] [IsAlgClosed B] {a b c : B}
set_option maxHeartbeats 2200000

theorem scaleDegree {F : Type} [Field F] {p : F[X]} {s : F} (hs : s ≠ 0) :
    (C s * p).natDegree = p.natDegree ∧
    finrank F p.SplittingField ≤ finrank F (C s * p).SplittingField := by
  refine ⟨natDegree_C_mul hs,?_⟩
  let E := (C s * p).SplittingField
  have sp : (p.map (algebraMap F E)).Splits := by
    have w := (SplittingField.splits (C s * p)).C_mul (algebraMap F E s⁻¹)
    rw [Polynomial.map_mul,Polynomial.map_C,← mul_assoc,← map_mul,← map_mul,
      inv_mul_cancel₀ hs,map_one,map_one,one_mul] at w
    exact w
  let i := SplittingField.lift p sp
  exact LinearMap.finrank_le_finrank_of_injective (f := i.toLinearMap) i.injective

theorem planeGroup (u : Mass a b c) {s : Fr B} (hs : s ≠ 0) :
    let p := FixedMass.P (loc a) (loc b) (loc c) (s*coord 0) (s*coord 1) (s*coord 2)
    p.natDegree = 7 ∧ 5040 ≤ finrank (Fr B) p.SplittingField := by
  have eq : FixedMass.P (loc a) (loc b) (loc c) (s*coord 0) (s*coord 1) (s*coord 2) =
      C s * fixed a b c := by
    rw [fixedChart u]
    change _ = C s * FixedMass.P (loc a) (loc b) (loc c) (coord 0) (coord 1) (coord 2)
    rw [linearNet (u.map loc),linearNet (u.map loc) (coord 0)]
    simp only [map_mul,mul_add,mul_assoc]
  dsimp only
  rw [eq]
  obtain ⟨d,h⟩ := scaleDegree (p := fixed a b c) hs
  exact ⟨d.trans (fixedDegree u),(fixedSize u).trans h⟩

theorem planeIrred (u : Mass a b c) {s : Fr B} (hs : s ≠ 0) {k : ℕ} (small : k ≤ 3)
    (f : GenericSeven.A →+* Fr B)
    (e : GenericSeven.universal.map f =
      FixedMass.P (loc a) (loc b) (loc c) (s*coord 0) (s*coord 1) (s*coord 2)) :
    Irreducible ((family k).map f) := by
  obtain ⟨d,h⟩ := planeGroup u hs
  rw [transportEq _ _ (by rw [e]; exact d),e]
  exact normalizedIrred d h small
#print axioms planeIrred
end
end TraceSeven
