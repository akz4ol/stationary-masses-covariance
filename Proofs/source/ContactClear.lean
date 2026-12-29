import ContactSym
open MvPolynomial
namespace TraceSeven.Contact
noncomputable section
variable {R : Type} [CommRing R]
theorem clear (p : Lab R) (d : R) (v : Seven → R) :
    ∃ (n : ℕ) (r : R), ∀ {K : Type} [CommRing K] (f : R →+* K) (x : Seven → K),
      (∀ i, f (v i) = f d * x i) →
      f r = f d ^ n * eval₂Hom f x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,a,?_⟩
    intros
    simp
  | add p q hp hq =>
    obtain ⟨m,a,ha⟩ := hp
    obtain ⟨n,b,hb⟩ := hq
    refine ⟨m+n,a*d^n+b*d^m,?_⟩
    intro K _ f x h
    rw [map_add,map_mul,map_mul,map_pow,map_pow,ha f x h,hb f x h,map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,a,ha⟩ := hp
    refine ⟨m+1,a*v i,?_⟩
    intro K _ f x h
    rw [map_mul,ha f x h,h,map_mul,pow_succ]
    simp only [eval₂Hom_X']
    ring
#print axioms clear
end
end TraceSeven.Contact
