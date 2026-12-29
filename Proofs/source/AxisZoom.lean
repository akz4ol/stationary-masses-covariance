import AxisDegree
open Polynomial
namespace HeightDet
noncomputable section
abbrev scalarQ : ℚ →+* Q2 := C.comp C
def putXY (x y : Q2) := eval₂RingHom (eval₂RingHom scalarQ x) y
theorem putX (x y : Q2) : putXY x y (C X) = x := by
  rw [putXY,coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_X]
theorem putY (x y : Q2) : putXY x y X = y := eval₂_X _ _
theorem scalarMap {R : Type} [CommRing R] (f : Q2 →+* R) (g : ℚ →+* R) (r : ℚ) :
    f (scalarQ r) = g r := DFunLike.congr_fun (Subsingleton.elim (f.comp scalarQ) g) r

def zoom (p x y : ℤ) := putXY ((p:Q2)*C X+(x:Q2)) ((p:Q2)*X+(y:Q2))
theorem zoomNe {p : ℤ} (hp : p ≠ 0) (x y : ℤ) {F : Q2} (nz : F ≠ 0) :
    zoom p x y F ≠ 0 := by
  let t := scalarQ (p:ℚ)⁻¹
  let f := putXY (t*(C X-(x:Q2))) (t*(X-(y:Q2)))
  have w : (p:Q2)*t = 1 := by
    unfold t
    rw [← map_intCast scalarQ,← map_mul,mul_inv_cancel₀ (by exact_mod_cast hp : (p:ℚ) ≠ 0),map_one]
  have inv : f.comp (zoom p x y) = RingHom.id Q2 := by
    apply pairExt <;> simp only [RingHom.comp_apply,zoom,putX,putY,map_add,map_mul,map_intCast,
      f,← mul_assoc,w,one_mul,sub_add_cancel,RingHom.id_apply]
  intro e
  have r := DFunLike.congr_fun inv F
  rw [RingHom.comp_apply,e,map_zero] at r
  exact nz r.symm

theorem zoomBound {F : Q2} {d : ℕ} (h : LineBound F d) (p x y : ℤ) :
    LineBound (zoom p x y F) d := by
  intro φ a b
  have s (f : ℚ[X]) (u : f.natDegree ≤ 1) (z : ℤ) :
      ((p:ℚ[X])*f+(z:ℚ[X])).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      simpa using u
    simp
  apply h (φ.comp (zoom p x y)) <;>
    simp only [RingHom.comp_apply,zoom,putX,putY,map_add,map_mul,map_intCast]
  · exact s _ a _
  exact s _ b _

theorem zoomEval (F : Q2) (p x y a b : ℤ) :
    ratPair a b (zoom p x y F) = ratPair (p*a+x) (p*b+y) F := by
  have e : (ratPair a b).comp (zoom p x y) = ratPair (p*a+x) (p*b+y) := by
    apply pairExt <;> simp [zoom,putX,putY,ratPair]
  exact DFunLike.congr_fun e F
end
end HeightDet
