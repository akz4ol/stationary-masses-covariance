import FixedGroup
import Values
import ValueTransfer
open Polynomial Sectional GenericSeven
namespace FixedMass
noncomputable section
variable {K : Type} [Field K] {a b c : K}

theorem Mass.map {L : Type} [Field L] (u : Mass a b c) (j : K →+* L) :
    Mass (j a) (j b) (j c) := by
  constructor <;> simp only [← map_add,← map_ofNat j 2,← map_mul,← map_one j,
    map_ne_zero_iff _ j.injective,j.injective.eq_iff]
  all_goals first | exact u.total | exact u.na | exact u.nb | exact u.nc | exact u.ab | exact u.bc | exact u.ca | exact j.injective.ne u.ha | exact j.injective.ne u.hb | exact j.injective.ne u.hc

abbrev loc : K →+* Fr K := (algebraMap (R K) (Fr K)).comp MvPolynomial.C
abbrev coord (i : Fin 3) : Fr K := algebraMap (R K) (Fr K) (MvPolynomial.X i)
def args (a b c : K) : Fin 5 → Fr K :=
  ![loc a,loc b,loc a * loc b + coord 0,loc a * loc c + coord 1,loc b * loc c + coord 2]

theorem Pmap {L : Type} [Field L] (j : K →+* L) (x y z : K) :
    (P a b c x y z).map j = P (j a) (j b) (j c) (j x) (j y) (j z) := by
  rw [P,maps,P]
  congr 1
  funext t
  fin_cases t <;> simp

theorem fixedChart [CharZero K] (u : Mass a b c) :
    fixed a b c = chart (args a b c) := by
  change fixed a b c = P (loc a) (loc b) (loc c) (coord 0) (coord 1) (coord 2)
  rw [linearNet (u.map loc)]
  simp only [fixed,gen,combo,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_map,Pmap,map_one,map_zero]

theorem fixedDegree [CharZero K] [IsAlgClosed K] (u : Mass a b c) :
    (fixed a b c).natDegree = 7 := by
  have d : (fixed a b c).natDegree ≤ 7 := by rw [fixedChart u]; exact degreeBound _
  have h := (maximal _ d (fixedSize u)).2.2
  exact (card_rootSet_eq_natDegree (geometric u).1.separable
    (SplittingField.splits _)).symm.trans h
end
end FixedMass
