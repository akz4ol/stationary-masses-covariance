import AxisFactors
import FiniteClass
import Mathlib.RingTheory.Polynomial.GaussLemma
open Polynomial Finset
namespace HeightDet
noncomputable section
set_option maxHeartbeats 1600000

structure Component (F : Q2) (d : ℕ) : Prop where
  irr : Irreducible F
  bounds : Axes F d

theorem components {F : Q2} {d : ℕ} (nz : F ≠ 0) (h : LineBound F d) :
    ∃ T : Finset Q2, T.card ≤ 2*d ∧ (∀ G ∈ T, Component G d) ∧
      ∀ x y : ℤ, ratPair x y F = 0 → ∃ G ∈ T, ratPair x y G = 0 := by
  obtain ⟨T,t,l,r⟩ := factorSet F nz
  have v := h.axes
  exact ⟨T,t.trans (by rw [two_mul]; exact Nat.add_le_add v.fst v.snd),
    fun G g => ⟨(l G g).1,v.divisor nz (l G g).2⟩,r⟩

theorem Component.irred {F : Q2} {d : ℕ} (h : Component F d) (pos : F.natDegree ≠ 0) :
    Irreducible (F.map inc) :=
  (h.irr.isPrimitive pos).irreducible_iff_irreducible_map_fraction_map.mp h.irr

theorem Component.noVertical {F : Q2} {d : ℕ} (h : Component F d) (pos : F.natDegree ≠ 0)
    (x : ℚ) : F.map (evalRingHom x) ≠ 0 := by
  intro e
  have dv : C (X - C x) ∣ F := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply dvd_iff_isRoot.mpr
    have w := congrArg (fun f : ℚ[X] => f.coeff i) e
    simpa only [IsRoot.def,coeff_map,coeff_zero,coe_evalRingHom] using w
  have z := h.irr.isPrimitive pos _ dv
  have a := natDegree_eq_zero_of_isUnit z
  rw [natDegree_X_sub_C] at a
  contradiction
#print axioms components
end
end HeightDet
