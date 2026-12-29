import Orbit
import Reduction
import Mathlib.RingTheory.Polynomial.Resultant.Basic
open Polynomial GenericSeven HilbertLocal Module
namespace HeightCount
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def atQ (u : Point) : Param →+* ℚ := MvPolynomial.eval u
def special (P : Param[X]) (u : Point) := P.map (atQ u)
def disc (P : Param[X]) := resultant P P.derivative P.natDegree (P.natDegree-1)
def goodBase : Point := grid 0 0

theorem discTest (P : Param[X]) (hm : P.Monic) (u : Point) :
    atQ u (disc P) ≠ 0 ↔ (special P u).Separable := by
  rw [disc,← resultant_map_map,← derivative_map,← hm.natDegree_map (atQ u),
    ← natDegree_derivative,← isUnit_iff_ne_zero,isUnit_resultant_iff_isCoprime (hm.map _)]
  rfl

def normalized := universal.integralNormalization
theorem dU : universal.natDegree = 7 := by obtain ⟨_,_,d,_⟩ := witness; exact d
theorem mU : normalized.Monic :=
  monic_integralNormalization (by intro e; have d := dU; rw [e,natDegree_zero] at d; contradiction)
theorem dN (v : Point) : (special normalized v).natDegree = 7 := by
  rw [special,mU.natDegree_map,normalized,natDegree_integralNormalization,dU]

theorem transport (v : Point) (h : atQ v universal.leadingCoeff ≠ 0) :
    (chart v).natDegree = 7 ∧
    finrank ℚ (special normalized v).SplittingField = finrank ℚ (chart v).SplittingField := by
  have a : universal.map (atQ v) = chart v := by rw [universal,maps]; simp [atQ,Function.comp_def]
  have d := (natDegree_map_of_leadingCoeff_ne_zero _ h).trans dU
  rw [a] at d
  have e : special normalized v = (chart v).integralNormalization := by
    rw [special,normalized,← integralNormalization_map _ _ h,a]
  have z : chart v ≠ 0 := by intro eq; simp [eq] at d
  have iff (L : Type) [Field L] [Algebra ℚ L] :
      ((special normalized v).map (algebraMap ℚ L)).Splits ↔
      ((chart v).map (algebraMap ℚ L)).Splits := by
    rw [e,← integralNormalization_map _ _
      ((map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr (leadingCoeff_ne_zero.mpr z)),
      scaledSplit (Polynomial.map_ne_zero z)]
  let f := SplittingField.lift _ ((iff _).mpr (SplittingField.splits _))
  let g := SplittingField.lift _ ((iff _).mp (SplittingField.splits _))
  exact ⟨d,le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective)
    (LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.injective)⟩

def guardPoly := universal.leadingCoeff * disc normalized
theorem baseBig : atQ goodBase guardPoly ≠ 0 ∧
    5040 ≤ finrank ℚ (special normalized goodBase).SplittingField := by
  obtain ⟨d,s⟩ := HilbertLocal.full (gridSat 0 0)
  have h : atQ goodBase universal.leadingCoeff ≠ 0 := by
    intro z
    have l := natDegree_map_lt' (p := universal) (f := atQ goodBase) z (by rw [dU]; decide)
    rw [dU,universal,maps] at l
    simp [atQ,goodBase,Function.comp_def,d] at l
  have t := s.trans_eq (transport goodBase h).2.symm
  refine ⟨?_,t⟩
  rw [guardPoly,map_mul]
  exact mul_ne_zero h ((discTest _ mU _).mpr
    (GenericSeven.irreducible _ (dN _).le t).separable)

def coverOf (F : Labels[X]) := F.map (fromCoeffs normalized).toRingHom

theorem specializes {v : Point} (f : Frame (special normalized v))
    {y : Labels} {F : Labels[X]} (e : F.map es.toRingHom = resolvent y) :
    (special (coverOf F) v).map (algebraMap ℚ (special normalized v).SplittingField) = specRes f y := by
  let E := (special normalized v).SplittingField
  let j := algebraMap ℚ E
  have b : (j.comp (atQ v)).comp (fromCoeffs normalized).toRingHom =
      (MvPolynomial.aeval f.z).toRingHom.comp es.toRingHom := by
    have u := rootsSub f.z _ f.product
    let a : Param →ₐ[ℚ] E := (Algebra.ofId ℚ E).comp (MvPolynomial.aeval v)
    have t : a.comp (fromCoeffs normalized) =
        fromCoeffs ((special normalized v).map j) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [fromCoeffs,AlgHom.comp_apply,MvPolynomial.aeval_X,special,coeff_map]
      simp [a,j,atQ]
    exact congrArg AlgHom.toRingHom (t.trans u)
  change ((F.map (fromCoeffs normalized).toRingHom).map (atQ v)).map j = _
  rw [specRes,← e,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map]
  exact congrArg (Polynomial.map · F) b

def RootAt (P : Param[X]) (v : Point) := ∃ q : ℚ, eval q (special P v) = 0
theorem cover :
    ∃ P : Param[X], P.Monic ∧ (special P goodBase).Separable ∧ ¬ RootAt P goodBase ∧
    ∀ v, atQ v guardPoly ≠ 0 → ¬ fullDegree (chart v) → RootAt P v := by
  have frameAt (v : Point) (h : atQ v guardPoly ≠ 0) :
      Nonempty (Frame (special normalized v)) := by
    rw [guardPoly,map_mul] at h
    exact frame _ (mU.map _) (dN _) ((discTest _ mU v).mp (right_ne_zero_of_mul h))
  obtain ⟨f⟩ := frameAt goodBase baseBig.1
  obtain ⟨y,sep,no⟩ := anchor f baseBig.2
  obtain ⟨F,e,m⟩ := symmetricLift y
  refine ⟨coverOf F,m.map _,?_,?_,?_⟩
  · rw [← specializes f e,separable_map] at sep
    exact sep
  · rintro ⟨q,hq⟩
    apply no q
    erw [← specializes f e,eval_map_apply,hq,map_zero]
  · intro v h drop
    obtain ⟨g⟩ := frameAt v h
    rw [guardPoly,map_mul] at h
    obtain ⟨d,t⟩ := transport v (left_ne_zero_of_mul h)
    have lt : finrank ℚ (special normalized v).SplittingField < 5040 := by
      rw [t]; exact lt_of_not_ge (fun j => drop ⟨d,j⟩)
    obtain ⟨q,hq⟩ := small g y lt
    erw [← specializes g e,eval_map_apply] at hq
    exact ⟨q,(map_eq_zero_iff _ (algebraMap ℚ (special normalized v).SplittingField).injective).mp hq⟩
#print axioms cover
end
end HeightCount
