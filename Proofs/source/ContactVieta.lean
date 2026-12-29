import ContactClear
open Polynomial
namespace TraceSeven.Contact
noncomputable section
variable {R K : Type} [CommRing R] [CommRing K]
set_option maxHeartbeats 1800000
def elem (z : Seven → K) (i : Seven) :=
  (∏ j, (X + C (z j)) : K[X]).coeff (7-(i.val+1))
theorem elemImage (f : R →+* K) (z : Seven → K) (i : Seven) :
    (MvPolynomial.eval₂Hom f z) (MvPolynomial.esymm Seven R (i.val+1)) = elem z i := by
  have h := MvPolynomial.prod_X_add_C_coeff R Seven (7-(i.val+1))
    (by rw [Fintype.card_fin]; omega)
  have e : Fintype.card Seven - (7-(i.val+1)) = i.val+1 := by
    rw [Fintype.card_fin]; omega
  rw [e] at h
  rw [← h,← coeff_map,Polynomial.map_prod]
  simp [elem]
theorem recover (a b r : R[X]) : ∃ F : Lab R, ∀ {L : Type} [CommRing L]
    (f : R →+* L) (z : Seven → L),
    MvPolynomial.eval₂Hom f (elem z) F = witness (a.map f) (b.map f) (r.map f) z := by
  obtain ⟨F,h⟩ := descent a b r
  refine ⟨F,?_⟩
  intro L _ f z
  let v := MvPolynomial.eval₂Hom f z
  let m : Lab R →ₐ[R] Lab R :=
    MvPolynomial.aeval (fun i : Seven => MvPolynomial.esymm Seven R (i+1))
  have c : v.comp MvPolynomial.C = f := by ext; simp [v]
  have x : v ∘ MvPolynomial.X = z := by funext i; simp [v]
  have t : MvPolynomial.eval₂Hom f (elem z) = v.comp m.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [m,v]
    · intro i; simp [m,v]; exact (elemImage f z i).symm
  rw [t,RingHom.comp_apply]
  change v (m F) = _
  change m F = _ at h
  rw [h,specialize,c,x]
#print axioms recover
end
end TraceSeven.Contact
