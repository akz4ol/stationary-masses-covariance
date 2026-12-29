import SpecialLine
import PencilSpan
open Polynomial Module
namespace Sectional
noncomputable section
variable {K B : Type} [Field K] [Field B]

def combo (p q r : K[X]) : (R K)[X] :=
  C (MvPolynomial.X 0) * p.map MvPolynomial.C +
  C (MvPolynomial.X 1) * q.map MvPolynomial.C +
  C (MvPolynomial.X 2) * r.map MvPolynomial.C

theorem comboDegree {p q r : K[X]} (hp : p.natDegree ≤ 7)
    (hq : q.natDegree ≤ 7) (hr : r.natDegree ≤ 7) : (combo p q r).natDegree ≤ 7 := by
  unfold combo
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hp))
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hq))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hr)

theorem comboMap (p q r : K[X]) (i : K →+* B) (x y z : B) :
    let f : R B →ₐ[B] B := MvPolynomial.aeval ![x,y,z]
    ((combo p q r).map (MvPolynomial.map i)).map f.toRingHom =
      C x * p.map i + C y * q.map i + C z * r.map i := by
  let f : R B →ₐ[B] B := MvPolynomial.aeval ![x,y,z]
  let h := f.toRingHom.comp (MvPolynomial.map (σ := Fin 3) i)
  have e : h.comp MvPolynomial.C = i := by
    apply RingHom.ext
    intro t
    change f (MvPolynomial.map i (MvPolynomial.C t)) = _
    rw [MvPolynomial.map_C,MvPolynomial.aeval_C]
    rfl
  have v (j : Fin 3) : h (MvPolynomial.X j) = ![x,y,z] j := by
    change f (MvPolynomial.map i (MvPolynomial.X j)) = _
    rw [MvPolynomial.map_X,MvPolynomial.aeval_X]
  dsimp only
  rw [Polynomial.map_map]
  change (combo p q r).map h = _
  simp only [combo,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_map,e,v,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl
end
end Sectional
