import ContactPerm
open Polynomial
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R]
abbrev Lab (R : Type) [CommRing R] := MvPolynomial Seven R
def symbolic (a b r : R[X]) : Lab R :=
  witness (a.map MvPolynomial.C) (b.map MvPolynomial.C) (r.map MvPolynomial.C) MvPolynomial.X
theorem specialize {K : Type} [CommRing K] (f : Lab R →+* K) (a b r : R[X]) :
    f (symbolic a b r) = witness (a.map (f.comp MvPolynomial.C))
      (b.map (f.comp MvPolynomial.C)) (r.map (f.comp MvPolynomial.C)) (f ∘ MvPolynomial.X) := by
  simp only [symbolic,witnessMap,Polynomial.map_map]
theorem invariant (a b r : R[X]) : (symbolic a b r).IsSymmetric := by
  intro g
  let f := (MvPolynomial.rename g : Lab R →ₐ[R] Lab R).toRingHom
  have c : f.comp MvPolynomial.C = (MvPolynomial.C : R →+* Lab R) := by
    ext; simp [f]
  have x : f ∘ MvPolynomial.X = MvPolynomial.X ∘ g := by
    funext i; simp [f]
  change f (symbolic a b r) = _
  rw [specialize,c,x,permWitness]
  rfl
theorem descent (a b r : R[X]) : ∃ F : Lab R,
    (MvPolynomial.aeval (fun i : Seven => MvPolynomial.esymm Seven R (i+1))) F =
    symbolic a b r := by
  obtain ⟨p,hp⟩ := (MvPolynomial.esymmAlgHom_fin_bijective R 7).2 ⟨_,invariant a b r⟩
  have t := congrArg (fun x : MvPolynomial.symmetricSubalgebra Seven R => x.val) hp
  change (MvPolynomial.esymmAlgHom Seven R 7 p).val = symbolic a b r at t
  rw [MvPolynomial.esymmAlgHom_apply] at t
  exact ⟨p,t⟩
#print axioms descent
end
end TraceSeven.Contact
