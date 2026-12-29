import TracePlane
import Planar
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
open Polynomial Sectional FixedMass HeightDet
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
abbrev q : ℚ →+* Q2 := C.comp C
def slice (a b n t : ℚ) : GenericSeven.A →+* Q2 :=
  MvPolynomial.eval₂Hom q ![q a,q b,C X*q t,X*q t,q n]

theorem restrictChart {B : Type} [Field B] [CharZero B] (j : ℚ →+* B)
    (a b n t : ℚ) (x y : B) :
    let f := eval₂RingHom (eval₂RingHom j x) y
    GenericSeven.universal.map (f.comp (slice a b n t)) =
      GenericSeven.chart ![j a,j b,x*j t,y*j t,j n] := by
  dsimp only
  rw [GenericSeven.universal,GenericSeven.maps]
  congr 1
  funext i
  fin_cases i <;> simp [slice,q,eval₂_mul]
  ring

theorem sliceIrred {a b c n t : ℚ} (u : Mass a b c) (hn : n ≠ b*c)
    (ht : t ≠ 0) {k : ℕ} (small : k ≤ 3) :
    Irreducible (((family k).map (slice a b n t)).map keyMap) := by
  let B := AlgebraicClosure ℚ
  let i := algebraMap ℚ B
  let j : ℚ →+* Fr B := loc.comp i
  have nz : coord (K := B) 2 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R B) (Fr B))).mpr (MvPolynomial.X_ne_zero _)
  let s := j (n-b*c) / coord 2
  have hs : s ≠ 0 := div_ne_zero ((map_ne_zero_iff j j.injective).mpr (sub_ne_zero.mpr hn)) nz
  let x := (j a*j b+s*coord 0) / j t
  let y := (j a*j c+s*coord 1) / j t
  let f := eval₂RingHom (eval₂RingHom j x) y
  have m := (famMon k).map (slice a b n t)
  apply (Monic.irreducible_iff_irreducible_map_fraction_map m).mp
  apply Monic.irreducible_of_irreducible_map f _ m
  rw [Polynomial.map_map]
  apply planeIrred (u.map i) hs small
  rw [restrictChart j a b n t x y]
  have z : j t ≠ 0 := (map_ne_zero_iff j j.injective).mpr ht
  have e : j n = j b*j c+s*coord 2 := by
    rw [show s*coord 2 = j (n-b*c) from div_mul_cancel₀ _ nz,map_sub,map_mul]
    ring
  unfold x y
  rw [div_mul_cancel₀ _ z,div_mul_cancel₀ _ z,e]
  rfl
#print axioms sliceIrred
end
end TraceSeven
