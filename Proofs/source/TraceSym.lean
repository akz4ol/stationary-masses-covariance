import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
open Polynomial Equiv
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
abbrev Seven := Fin 7
abbrev G := Perm Seven
abbrev Labels := MvPolynomial Seven ℤ
def subsets (k : ℕ) : Finset (Finset Seven) := Finset.univ.powersetCard k

theorem member (s : Finset Seven) (k : ℕ) : s ∈ subsets k ↔ s.card = k := by
  simp [subsets]

theorem size (k : ℕ) : (subsets k).card = Nat.choose 7 k := by
  simp [subsets]

def traceSum (s : Finset Seven) : Labels := ∑ i ∈ s, MvPolynomial.X i
def resolvent (k : ℕ) := ∏ s ∈ subsets k, (X - C (traceSum s))

theorem symmetricRes (k n : ℕ) : (Polynomial.coeff (resolvent k) n).IsSymmetric := by
  intro g
  let r := (MvPolynomial.rename g : Labels →ₐ[ℤ] Labels).toRingHom
  have a : (resolvent k).map r = resolvent k := by
    rw [resolvent,Polynomial.map_prod]
    refine Finset.prod_bij (fun s _ => s.map g.toEmbedding)
      (fun s h => by rw [member,Finset.card_map]; exact (member _ _).mp h)
      (fun _ _ _ _ e => Finset.map_injective _ e) ?_ ?_
    · intro s h
      let t := s.map g.symm.toEmbedding
      have e : t.map g.toEmbedding = s := by ext; simp [t]
      exact ⟨t,by rw [member,← Finset.card_map (f := g.toEmbedding),e]; exact (member _ _).mp h,e⟩
    · intro s _
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,traceSum,traceSum,map_sum,
        Finset.sum_map]
      simp [r]
  exact (coeff_map r n).symm.trans (congrArg (fun p : Labels[X] => p.coeff n) a)

def es : Labels →ₐ[ℤ] Labels :=
  MvPolynomial.aeval fun i : Seven => MvPolynomial.esymm Seven ℤ (i+1)

theorem symmetricLift (k : ℕ) :
    ∃ F : Labels[X], F.map es.toRingHom = resolvent k ∧ F.Monic := by
  have h : Function.Bijective (MvPolynomial.esymmAlgHom Seven ℤ 7) :=
    MvPolynomial.esymmAlgHom_fin_bijective ℤ 7
  have w : resolvent k ∈ Polynomial.lifts es.toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨p,hp⟩ := h.2 ⟨_,symmetricRes k n⟩
    refine ⟨p,?_⟩
    have t := congrArg (fun a : MvPolynomial.symmetricSubalgebra Seven ℤ => a.val) hp
    change (MvPolynomial.esymmAlgHom Seven ℤ 7 p).val = (resolvent k).coeff n at t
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

def fromCoeffs {R : Type} [CommRing R] [Algebra ℤ R] (f : R[X]) : Labels →ₐ[ℤ] R :=
  MvPolynomial.aeval fun i : Seven => f.coeff (7-(i.val+1))

theorem rootsSub {E : Type} [Field E] [Algebra ℤ E] (z : Seven → E)
    (f : E[X]) (hf : f = ∏ i, (X + C (z i))) :
    fromCoeffs f = (MvPolynomial.aeval z).comp es := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [fromCoeffs,AlgHom.comp_apply,es,MvPolynomial.aeval_X]
  have h := MvPolynomial.prod_X_add_C_coeff ℤ Seven (7-(i.val+1)) (by rw [Fintype.card_fin]; omega)
  have e : Fintype.card Seven - (7-(i.val+1)) = i.val+1 := by
    rw [Fintype.card_fin]; omega
  rw [e] at h
  rw [← h]
  erw [← coeff_map (MvPolynomial.aeval z).toRingHom,Polynomial.map_prod,hf]
  simp only [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
end
end TraceSeven
