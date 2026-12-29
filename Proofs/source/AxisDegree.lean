import Planar
open Polynomial
namespace HeightDet
noncomputable section
set_option maxHeartbeats 1600000

def exchange : Q2 →+* Q2 := eval₂RingHom (eval₂RingHom (C.comp C) X) (C X)
theorem exchX : exchange (C X) = X := by
  rw [exchange,coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_X]
theorem exchY : exchange X = C X := eval₂_X _ _

theorem pairExt {R : Type} [CommRing R] (f g : Q2 →+* R)
    (x : f (C X) = g (C X)) (y : f X = g X) : f = g := by
  apply Polynomial.ringHom_ext' _ y
  exact Polynomial.ringHom_ext' (Subsingleton.elim _ _) x

theorem exchTwice (F : Q2) : exchange (exchange F) = F := by
  have e : exchange.comp exchange = RingHom.id Q2 := by
    apply pairExt <;> simp [exchX,exchY]
  exact DFunLike.congr_fun e F

theorem LineBound.exch {F : Q2} {d : ℕ} (h : LineBound F d) :
    LineBound (exchange F) d := by
  intro f x y
  exact h (f.comp exchange) (by simpa [exchX] using y) (by simpa [exchY] using x)

theorem LineBound.height {F : Q2} {d : ℕ} (h : LineBound F d) : F.natDegree ≤ d := by
  by_cases e : F = 0
  · simp [e]
  obtain ⟨x,hx⟩ : ∃ x : ℚ, F.leadingCoeff.eval x ≠ 0 := by
    by_contra! w
    apply leadingCoeff_ne_zero.mpr e
    exact Polynomial.funext fun x => (w x).trans eval_zero.symm
  have v := h (Polynomial.mapRingHom (evalRingHom x)) (by simp) (by simp)
  change (F.map (evalRingHom x)).natDegree ≤ d at v
  rwa [natDegree_map_of_leadingCoeff_ne_zero (evalRingHom x) (show evalRingHom x F.leadingCoeff ≠ 0 from hx)] at v
end
end HeightDet
