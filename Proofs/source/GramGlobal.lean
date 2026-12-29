import GramClass
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Fintype.BigOperators
open Finset
namespace NormCount
noncomputable section
abbrev Tags (m : ℕ) := ∀ p : ↥m.primeFactors, Fin (m.factorization p.val + 1)

theorem tagSize {m : ℕ} (hm : m ≠ 0) : Fintype.card (Tags m) = m.divisors.card := by
  unfold Tags
  rw [Fintype.card_pi,Nat.card_divisors hm]
  simp only [Fintype.card_fin]
  exact prod_attach m.primeFactors (fun p => m.factorization p + 1)

theorem globalClass {I : Type} {M : ℤ} (hm : M ≠ 0) (g : I → I → ℤ) (h : Gram g M) :
    ∃ f : I → Tags M.natAbs, ∀ x y, f x = f y → M ∣ 2*g x y := by
  let m := M.natAbs
  have mn : m ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have step (p : ↥m.primeFactors) :
      ∃ f : I → Fin (m.factorization p.val + 1), ∀ x y, f x = f y →
        (p.val:ℤ)^(m.factorization p.val) ∣ 2*g x y := by
    have pp := (Nat.mem_primeFactors.mp p.property).1
    apply localClass (Int.prime_iff_natAbs_prime.mpr (by simpa using pp)) _ h
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]
    exact (pp.pow_dvd_iff_le_factorization mn).mpr le_rfl
  choose f a using step
  refine ⟨fun x p => f p x,fun x y e => ?_⟩
  rw [← Int.natAbs_dvd_natAbs,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp dv
  by_cases z : k = 0
  · simp [z]
  have pm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self _ z).trans dv,mn⟩
  have b := a ⟨p,pm⟩ x y (congrFun e ⟨p,pm⟩)
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast] at b
  exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization mn).mp dv)).trans b

theorem normTags {D M : ℤ} (hm : M ≠ 0) (S : Finset Pair) (h : ∀ x ∈ S, norm D x = M) :
    ∃ f : ↥S → Tags M.natAbs, ∀ x y, f x = f y → M ∣ 2*dot D x.val y.val := by
  apply globalClass hm (fun x y : ↥S => dot D x.val y.val)
  refine ⟨fun i => h _ i.property,fun a b x y => ?_⟩
  have t := gram D a.val b.val x.val y.val
  rw [h _ a.property,h _ b.property] at t
  exact t
#print axioms normTags
end
end NormCount
