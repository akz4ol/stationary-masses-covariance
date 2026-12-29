import RectDegree
import RectCross
open Polynomial Finset
namespace HeightDet
noncomputable section
variable {F G : Q2} {d : ℕ}
theorem sameComponent (h : Component F d) (nz : G ≠ 0)
    (a : (exchange G).natDegree ≤ (exchange F).natDegree) (b : G.natDegree ≤ F.natDegree)
    (dv : F ∣ G) : Component G d := by
  have z : weight2 G ≤ weight2 F := Nat.add_le_add a b
  refine ⟨?_,a.trans h.bounds.fst,b.trans h.bounds.snd⟩
  obtain ⟨r,rfl⟩ := dv
  have nr := (mul_ne_zero_iff.mp nz).2
  have u : IsUnit r := by
    by_contra nu
    have p := weightPos nr nu
    rw [weightMul h.irr.ne_zero nr] at z
    omega
  exact (irreducible_mul_isUnit u).mpr h.irr

theorem intVertical {P : Bi} (h : Component (rationalize P) d)
    (pos : (rationalize P).natDegree ≠ 0) (x : ℤ) : line P x ≠ 0 := by
  intro e
  apply h.noVertical pos (x:ℚ)
  have eq : (evalRingHom (x:ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
      (Int.castRingHom ℚ).comp (evalRingHom x) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp
  rw [rationalFormula,Polynomial.coe_mapRingHom,Polynomial.map_map,eq,← Polynomial.map_map]
  unfold line at e
  rw [e,Polynomial.map_zero]
end
end HeightDet
