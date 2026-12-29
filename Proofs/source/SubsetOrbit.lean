import GenericGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset
open Polynomial Finset GenericSeven
namespace HalfMass
noncomputable section
open scoped Classical

theorem moveSet {α : Type} [Fintype α] {s t : Finset α} (d : s.card = t.card) :
    ∃ e : Equiv.Perm α, s.map e.toEmbedding = t := by
  let f : {x // x ∈ s} ≃ {x // x ∈ t} :=
    Fintype.equivOfCardEq (by simpa using d)
  refine ⟨f.extendSubtype,eq_of_subset_of_card_le ?_ (by rw [card_map,d])⟩
  intro y hy
  obtain ⟨x,h,rfl⟩ := mem_map.mp hy
  exact f.extendSubtype_mem x h

local instance split : Fact ((P.map (algebraMap K P.SplittingField)).Splits) :=
  ⟨SplittingField.splits P⟩
abbrev Roots7 := P.rootSet P.SplittingField
def action := Gal.galActionHom P P.SplittingField

theorem orbit (s : Finset Roots7) :
    univ.image (fun g : P.Gal => s.map (action g).toEmbedding) =
      univ.powersetCard s.card := by
  ext t
  simp only [mem_image,mem_univ,true_and,mem_powersetCard,subset_univ]
  constructor
  · rintro ⟨g,rfl⟩; exact card_map _
  · intro d
    obtain ⟨e,he⟩ := moveSet d.symm
    obtain ⟨g,hg⟩ := (maximal P degree.le lower5040).2.1.2 e
    exact ⟨g,by unfold action; rw [hg,he]⟩

theorem orbitSize (s : Finset Roots7) :
    (univ.image (fun g : P.Gal => s.map (action g).toEmbedding)).card = Nat.choose 7 s.card := by
  rw [orbit,card_powersetCard,card_univ,(maximal P degree.le lower5040).2.2]

theorem smallOrbits (s : Finset Roots7) (lo : 0 < s.card) (hi : s.card ≤ 3) :
    (univ.image (fun g : P.Gal => s.map (action g).toEmbedding)).card ∈
      ({7,21,35} : Finset ℕ) := by
  rw [orbitSize]
  interval_cases s.card <;> decide
end
end HalfMass
