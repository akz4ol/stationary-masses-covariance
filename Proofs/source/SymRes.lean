import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
open Polynomial Equiv
namespace HeightCount
noncomputable section
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
abbrev Seven := Fin 7
abbrev G := Perm Seven
abbrev Labels := MvPolynomial Seven ℚ
def proper : Finset (Finset G) := Finset.univ.filter fun s => s.Nonempty ∧ s ≠ Finset.univ
def orbitSum (y : Labels) (s : Finset G) := ∑ g ∈ s, MvPolynomial.rename g y
def resolvent (y : Labels) := ∏ s ∈ proper, (X - C (orbitSum y s))

theorem properMove (g : G) (s : Finset G) :
    s.map (Equiv.mulLeft g).toEmbedding ∈ proper ↔ s ∈ proper := by
  simp only [proper,Finset.mem_filter,Finset.mem_univ,true_and,Finset.map_nonempty]
  simp only [ne_eq,← Finset.card_eq_iff_eq_univ,Finset.card_map]

theorem symmetricRes (y : Labels) (n : ℕ) : (Polynomial.coeff (resolvent y) n).IsSymmetric := by
  intro g
  let r := (MvPolynomial.rename g : Labels →ₐ[ℚ] Labels).toRingHom
  have a : (resolvent y).map r = resolvent y := by
    rw [resolvent,Polynomial.map_prod]
    refine Finset.prod_bij (fun s _ => s.map (Equiv.mulLeft g).toEmbedding)
      (fun s h => (properMove g s).mpr h) (fun _ _ _ _ e => Finset.map_injective _ e) ?_ ?_
    · intro s h
      let t := s.map (Equiv.mulLeft g).symm.toEmbedding
      have e : t.map (Equiv.mulLeft g).toEmbedding = s := by ext; simp [t]
      exact ⟨t,(properMove g t).mp (e.symm ▸ h),e⟩
    · intro s _
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,orbitSum,orbitSum,map_sum,
        Finset.sum_map]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      change MvPolynomial.rename g (MvPolynomial.rename i y) =
        MvPolynomial.rename (g*i) y
      rw [MvPolynomial.rename_rename]
      rfl
  exact (coeff_map r n).symm.trans (congrArg (fun p : Labels[X] => p.coeff n) a)

def es : Labels →ₐ[ℚ] Labels :=
  MvPolynomial.aeval fun i : Seven => MvPolynomial.esymm Seven ℚ (i+1)

theorem symmetricLift (y : Labels) :
    ∃ F : Labels[X], F.map es.toRingHom = resolvent y ∧ F.Monic := by
  have h : Function.Bijective (MvPolynomial.esymmAlgHom Seven ℚ 7) :=
    MvPolynomial.esymmAlgHom_fin_bijective ℚ 7
  have w : resolvent y ∈ Polynomial.lifts es.toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨p,hp⟩ := h.2 ⟨_,symmetricRes y n⟩
    refine ⟨p,?_⟩
    have t := congrArg (fun a : MvPolynomial.symmetricSubalgebra Seven ℚ => a.val) hp
    change (MvPolynomial.esymmAlgHom Seven ℚ 7 p).val = (resolvent y).coeff n at t
    rw [MvPolynomial.esymmAlgHom_apply] at t
    exact t
  obtain ⟨F,hF⟩ := (mem_lifts _).mp w
  have inj : Function.Injective es.toRingHom := by
    intro a b e
    apply h.1
    apply Subtype.ext
    rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply]
    exact e
  refine ⟨F,hF,inj ?_⟩
  rw [← leadingCoeff_map_of_injective inj,hF,map_one]
  exact monic_prod_X_sub_C _ _

def fromCoeffs {R : Type} [CommRing R] [Algebra ℚ R] (f : R[X]) : Labels →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i : Seven => f.coeff (7-(i.val+1))

theorem rootsSub {E : Type} [Field E] [Algebra ℚ E] (z : Seven → E)
    (f : E[X]) (hf : f = ∏ i, (X + C (z i))) :
    fromCoeffs f = (MvPolynomial.aeval z).comp es := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [fromCoeffs,AlgHom.comp_apply,es,MvPolynomial.aeval_X]
  have h := MvPolynomial.prod_X_add_C_coeff ℚ Seven (7-(i.val+1)) (by rw [Fintype.card_fin]; omega)
  have e : Fintype.card Seven - (7-(i.val+1)) = i.val+1 := by
    rw [Fintype.card_fin]; omega
  rw [e] at h
  rw [← h]
  erw [← coeff_map (MvPolynomial.aeval z).toRingHom,Polynomial.map_prod,hf]
  simp only [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
end
end HeightCount
