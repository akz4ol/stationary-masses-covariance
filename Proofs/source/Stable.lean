import FactorImages
open Polynomial GenericSeven
namespace HalfMass
noncomputable section
open scoped Classical

theorem stableSet {F : Type} [Field F] {p g : F[X]} (s : p.Separable)
    (d : g ∣ p) :
    ∃ t : Finset p.SplittingField, t.card = g.natDegree ∧
      (∀ x ∈ t, x ∈ p.rootSet p.SplittingField) ∧
      ∀ σ : p.SplittingField ≃ₐ[F] p.SplittingField, ∀ x ∈ t, σ x ∈ t := by
  have hn := s.ne_zero
  have ng := (s.of_dvd d).ne_zero
  have sp := (SplittingField.splits p).of_dvd (Polynomial.map_ne_zero hn)
    (map_dvd (Polynomial.mapRingHom (algebraMap F p.SplittingField)) d)
  refine ⟨(g.rootSet p.SplittingField).toFinset,?_,?_,?_⟩
  · rw [Set.toFinset_card]
    exact card_rootSet_eq_natDegree (s.of_dvd d) sp
  · intro x h
    rw [Set.mem_toFinset,mem_rootSet_of_ne ng] at h
    rw [mem_rootSet_of_ne hn]
    obtain ⟨f,e⟩ := d
    exact (congrArg (aeval x) e).trans (by rw [map_mul,h,zero_mul])
  · intro σ x h
    rw [Set.mem_toFinset,mem_rootSet_of_ne ng] at h ⊢
    rw [aeval_algHom_apply,h,map_zero]
end
end HalfMass
