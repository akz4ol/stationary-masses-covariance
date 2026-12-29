import Extension
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Taylor
open Polynomial Module
namespace Sectional
noncomputable section

abbrev R (B : Type) [Field B] := MvPolynomial (Fin 3) B
abbrev Fr (B : Type) [Field B] := FractionRing (R B)
variable {B : Type} [Field B] [CharZero B]
def gen (p : (R B)[X]) := p.map (algebraMap (R B) (Fr B))

theorem specialize (p : (R B)[X]) (dp : p.natDegree ≤ 7)
    (f : R B →ₐ[B] B) (s : B) (a : B[X]) (da : a.natDegree = 7)
    (e : taylor s (p.map f.toRingHom) = a)
    (b : 5040 ≤ finrank B a.SplittingField) :
    5040 ≤ finrank (Fr B) (gen p).SplittingField := by
  have d : (p.map f.toRingHom).natDegree = 7 := by
    rw [← e,natDegree_taylor] at da; exact da
  have h : f p.leadingCoeff ≠ 0 := by
    intro z
    have dn : 7 ≤ p.natDegree := d ▸ natDegree_map_le (f := f.toRingHom) (p := p)
    have lt := natDegree_map_lt' (f := f.toRingHom) (p := p) z (by omega)
    omega
  apply b.trans
  refine Geometric.lower (Fr B) f p h (gen p).SplittingField ?_ a ?_
  · rw [IsScalarTower.algebraMap_eq (R B) (Fr B) (gen p).SplittingField,← Polynomial.map_map]
    exact SplittingField.splits (gen p)
  · intro E _ _ sp
    rw [← e,taylor_apply,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
    exact sp.comp_X_add_C _

omit [CharZero B] in
theorem descendSize {K : Type} [Field K] [CharZero K] (i : K →+* B)
    (p : (R K)[X])
    (h : 5040 ≤ finrank (Fr B) (gen (p.map (MvPolynomial.map i))).SplittingField) :
    5040 ≤ finrank (Fr K) (gen p).SplittingField := by
  let j : R K →+* Fr B := (algebraMap (R B) (Fr B)).comp (MvPolynomial.map i)
  have inj : Function.Injective j := (IsFractionRing.injective (R B) (Fr B)).comp
    (MvPolynomial.map_injective i i.injective)
  let e : Fr K →+* Fr B := IsFractionRing.lift inj
  have eq : e.comp (algebraMap (R K) (Fr K)) = j := by
    apply RingHom.ext
    intro x
    exact IsFractionRing.lift_algebraMap (K := Fr K) inj x
  apply le_trans _ (smaller e (gen p))
  rw [gen,Polynomial.map_map,eq]
  rw [gen,Polynomial.map_map] at h
  exact h
end
end Sectional
