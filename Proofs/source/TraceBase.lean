import TraceSym
open Polynomial Finset
namespace TraceSeven
noncomputable section

def recipe (k : ℕ) := (symmetricLift k).choose
theorem lifted (k : ℕ) : (recipe k).map es.toRingHom = resolvent k :=
  (symmetricLift k).choose_spec.1
theorem mon (k : ℕ) : (recipe k).Monic := (symmetricLift k).choose_spec.2

variable {R S : Type} [CommRing R] [CommRing S]
def equation (k : ℕ) (p : R[X]) := (recipe k).map (fromCoeffs p).toRingHom

theorem monicEq (k : ℕ) (p : R[X]) : (equation k p).Monic := (mon k).map _

theorem degreeEq [Nontrivial R] (k : ℕ) (p : R[X]) :
    (equation k p).natDegree = Nat.choose 7 k := by
  rw [equation,(mon k).natDegree_map,← (mon k).natDegree_map es.toRingHom,
    lifted,resolvent,natDegree_finsetProd_X_sub_C_eq_card,size]

theorem eqMap (k : ℕ) (p : R[X]) (f : R →+* S) :
    (equation k p).map f = equation k (p.map f) := by
  have h : (f.toIntAlgHom.comp (fromCoeffs p)) = fromCoeffs (p.map f) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [fromCoeffs,coeff_map]
  rw [equation,equation,Polynomial.map_map,← h]
  rfl

variable {E : Type} [Field E]
def value (z : Seven → E) (s : Finset Seven) := ∑ i ∈ s, z i

theorem splitEq (k : ℕ) {p : E[X]} (z : Seven → E)
    (hf : p = ∏ i, (X + C (z i))) :
    equation k p = ∏ s ∈ subsets k, (X - C (value z s)) := by
  rw [equation,rootsSub z p hf]
  change (recipe k).map ((MvPolynomial.aeval z : Labels →ₐ[ℤ] E).toRingHom.comp es.toRingHom) = _
  rw [← Polynomial.map_map,lifted,
    resolvent,Polynomial.map_prod]
  apply prod_congr rfl
  intro s _
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  simp [value,traceSum]

theorem isRootEq {k : ℕ} {p : E[X]} {z : Seven → E}
    (hf : p = ∏ i, (X + C (z i))) (s : Finset Seven) (hs : s.card = k) :
    (equation k p).eval (value z s) = 0 := by
  rw [splitEq k z hf,eval_prod]
  exact prod_eq_zero ((member s k).mpr hs) (by simp)
end
end TraceSeven
