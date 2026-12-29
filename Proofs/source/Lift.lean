import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
open NumberField
open scoped NumberField
namespace SepticLift
variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
theorem lift (p : ℕ) [Fact p.Prime] :
    ∃ (Q : Ideal (𝓞 E)) (_ : Q.IsMaximal) (σ : Gal(E/ℚ)),
      CharP (𝓞 E ⧸ Q) p ∧ ∀ x : 𝓞 E,
        Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x)^p := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsMaximal := Ideal.Quotient.maximal_of_isField P
    ((Int.quotientSpanNatEquivZMod p).toMulEquiv.isField (Field.toIsField (ZMod p)))
  obtain ⟨Q,hQ,h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 E) P
    (by
      intro x hx
      have hx' : x = 0 := by simpa [RingHom.mem_ker] using hx
      simp [hx'])
  have hp : (p : 𝓞 E) ∈ Q := by
    have t : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 E)) := h.symm ▸ Ideal.subset_span (by simp)
    simpa [Ideal.mem_comap] using t
  have hn : Q ≠ ⊥ := by
    intro e
    rw [e,Ideal.mem_bot] at hp
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp
  have : Finite (𝓞 E ⧸ Q) := (Ideal.absNorm_ne_zero_iff Q).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hn)
  obtain ⟨σ,hs⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(E/ℚ) Q
  refine ⟨Q,hQ,σ,(CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr ?_,fun x => ?_⟩
  · simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  · have c : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
      rw [show Q.under ℤ = P from h, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
        Nat.card_zmod]
    have t := AlgHom.IsArithFrobAt.mk_apply hs x
    rw [c] at t
    exact t
end SepticLift
