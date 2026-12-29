import PathSupport
open Polynomial HeightDet
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 1800000
def pencil (D B : ℚ[X]) : Q2 := (D.map C)*C X+B.map C

theorem pencilIrr {D B : ℚ[X]} (h : D ≠ 0) (c : IsCoprime D B)
    (d : ((pencil D B).map HeightDet.inc).natDegree = 7) :
    Irreducible ((pencil D B).map HeightDet.inc) := by
  have i : Irreducible (pencil D B) := by
    suffices a : Irreducible (Bivariate.swap (pencil D B)) by
      rwa [MulEquiv.irreducible_iff] at a
    rw [pencil,map_add,map_mul,Bivariate.swap_map_C,Bivariate.swap_X,Bivariate.swap_map_C]
    exact irreducible_C_mul_X_add_C h c.isRelPrime
  have n : (pencil D B).natDegree ≠ 0 := by
    have l : 7 ≤ (pencil D B).natDegree := d ▸ natDegree_map_le (f := HeightDet.inc)
    omega
  exact (i.isPrimitive n).irreducible_iff_irreducible_map_fraction_map.mp i

theorem pencilBase {D B : ℚ[X]} (h : D ≠ 0)
    (d : ((pencil D B).map HeightDet.inc).natDegree = 7)
    (f : ¬Irreducible ((pencil D B).map HeightDet.inc)) :
    ∃ z : AlgebraicClosure ℚ, aeval z D = 0 ∧ aeval z B = 0 := by
  have n : ¬IsCoprime D B := fun c => f (pencilIrr h c d)
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ (AlgebraicClosure ℚ) D B] at n
  push Not at n
  exact n
#print axioms pencilBase
end
end TraceSeven
