import ContactVieta
open Polynomial
namespace TraceSeven.Contact
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1800000
def reflected (a : R[X]) := -(a.comp (-X))
theorem reflectMap {K : Type} [CommRing K] (f : R →+* K) (a : R[X])
    (d : R) (z : Seven → K)
    (h : a.map f = C (f d) * ∏ j, (X - C (z j))) :
    (reflected a).map f = C (f d) * ∏ j, (X + C (z j)) := by
  rw [reflected,Polynomial.map_neg,map_comp,Polynomial.map_neg,Polynomial.map_X,h,
    mul_comp,C_comp,prod_comp]
  have u (i : Seven) : (X - C (z i)).comp (-X) = -(X + C (z i)) := by
    rw [sub_comp,X_comp,C_comp]; ring
  simp only [u,Finset.prod_neg,Finset.card_univ,Fintype.card_fin]
  ring
theorem guardExists (a b r : R[X]) (d : R) :
    ∃ (m : ℕ) (G : R), ∀ {K : Type} [CommRing K] (f : R →+* K) (z : Seven → K),
      a.map f = C (f d) * ∏ j, (X - C (z j)) →
      f G = f d ^ m * witness (a.map f) (b.map f) (r.map f) z := by
  obtain ⟨F,h⟩ := recover a b r
  obtain ⟨m,G,t⟩ := clear F d (fun i => (reflected a).coeff (7-(i.val+1)))
  refine ⟨m,G,?_⟩
  intro K _ f z hz
  rw [← h f z]
  apply t
  intro i
  rw [← coeff_map,reflectMap f a d z hz,coeff_C_mul]
  rfl
#print axioms guardExists
end
end TraceSeven.Contact
