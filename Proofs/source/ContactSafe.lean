import ContactRoots
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1800000
variable {R : Type} [CommRing R]
def Cert (a b r : R[X]) (G : R) :=
  ∀ {K : Type} [Field K] (f : R →+* K) (z : Seven → K),
    a.map f = C (f (a.coeff 7)) * ∏ j, (X - C (z j)) →
    (f G ≠ 0 ↔ f (a.coeff 7) ≠ 0 ∧ witness (a.map f) (b.map f) (r.map f) z ≠ 0)
theorem certExists (a b r : R[X]) : ∃ G, Cert a b r G := by
  obtain ⟨n,G,h⟩ := guardExists a b r (a.coeff 7)
  refine ⟨a.coeff 7 * G,?_⟩
  intro K _ f z hz
  rw [map_mul,h f z hz,mul_ne_zero_iff,mul_ne_zero_iff]
  exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,pow_ne_zero _ t.1,t.2⟩⟩

variable {a b r : R[X]} {G : R}
theorem Cert.safe (c : Cert a b r G) (f : R →+* ℚ)
    (d : (a.map f).natDegree = 7) (g : f G ≠ 0) :
    IsCoprime (a.map f) (b.map f) ∧
    (Frame (a.map f) (b.map f) (r.map f) → ∀ D q, ¬ solves (a.map f) (b.map f) (r.map f) D q) := by
  let j := algebraMap ℚ ACQ
  have size : ((a.map f).map j).natDegree = 7 := by
    rw [natDegree_map_eq_of_injective j.injective,d]
  obtain ⟨z,h⟩ := ordered _ size (IsAlgClosed.splits _)
  have e : a.map (j.comp f) = C ((j.comp f) (a.coeff 7)) * ∏ i, (X-C (z i)) := by
    rw [← Polynomial.map_map,← coeff_map (j.comp f),← Polynomial.map_map]
    exact h
  have w := ((c (j.comp f) z e).mp ((map_ne_zero_iff _ j.injective).mpr g)).2
  rw [← Polynomial.map_map,← Polynomial.map_map,← Polynomial.map_map] at w
  constructor
  · rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ACQ]
    intro x
    by_contra! bad
    have t : ((a.map f).map j).eval x = 0 := by rw [eval_map]; exact bad.1
    have k := leadingCoeff_ne_zero.mpr (show (a.map f).map j ≠ 0 by
      intro p; simp [p] at size)
    rw [leadingCoeff,size] at k
    conv_lhs at t => rw [h,eval_mul,eval_C,eval_prod]
    obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left k)
    rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hi
    apply w
    unfold witness
    have y : ((b.map f).map j).eval (z i) = 0 := by rw [← hi,eval_map]; exact bad.2
    rw [prod_eq_zero (mem_univ i) y,mul_zero,zero_mul]
  · exact fun frame _ _ s => w (frame.vanish s d j (evalRoot h))
#print axioms Cert.safe
end
end TraceSeven.Contact
