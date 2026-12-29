import GramGlobal
import GramGap
open Finset
namespace NormCount
variable {D M : ℤ} {B : ℕ}
abbrev Code (B : ℕ) := Bool × Bool × Fin (Nat.log 2 B + 1)

theorem count (hm : M ≠ 0) (hd : D ≠ 0) (S : Finset Pair)
    (h : ∀ x ∈ S, norm D x = M)
    (box : ∀ x ∈ S, x.1.natAbs ≤ B ∧ x.2.natAbs ≤ B) :
    S.card ≤ M.natAbs.divisors.card * (4*(Nat.log 2 B + 1))^2 := by
  obtain ⟨f,hf⟩ := normTags hm S h
  let c (x : ℤ) (u : x.natAbs ≤ B) : Code B :=
    (decide (x = 0),decide (0 ≤ x),⟨_,Nat.lt_succ_of_le (Nat.log_mono_right u)⟩)
  let z (x : ↥S) := (f x,c x.val.1 (box _ x.property).1,c x.val.2 (box _ x.property).2)
  have hc {x y : ℤ} {u v} (e : c x u = c y v) : cell x = cell y :=
    congrArg (fun t : Code B => (t.1,t.2.1,t.2.2.val)) e
  have inj : Function.Injective z := by
    intro x y e
    simp only [z,Prod.mk.injEq] at e
    exact Subtype.ext (tagGap (h _ x.property) (h _ y.property) hd hm
      (hf _ _ e.1) (hc (u := (box _ x.property).1) (v := (box _ y.property).1) e.2.1)
      (hc (u := (box _ x.property).2) (v := (box _ y.property).2) e.2.2))
  have w := Fintype.card_le_of_injective z inj
  rw [Fintype.card_coe,Fintype.card_prod,tagSize (Int.natAbs_ne_zero.mpr hm)] at w
  apply w.trans
  simp only [Code,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact le_of_eq (by ring)
#print axioms count
end NormCount
