import ProjectUniform
import LocalSlice
import HalfRad
open HeightCount HilbertLocal PositiveRegion Finset
namespace HalfMass
noncomputable section
open scoped Classical
def localExceptions (V : Set U) (d H : ℕ) :=
  (exceptions d H).filter fun u => realPoint u ∈ V

theorem degreeInclusion (V : Set U) (H : ℕ) :
    localExceptions V 5 H ⊆ localExceptions V 7 H := by
  intro u hu
  obtain ⟨p,l⟩ := mem_filter.mp hu
  obtain ⟨m,t,q,w,a,b⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,t,q,w,a,by omega⟩,l⟩

theorem localSharp (V : Set U) (hv : IsOpen V) (mem : AuditScope.u ∈ V) :
    ∃ C H₀ : ℕ, 0 < C ∧ ∀ H ≥ H₀,
      H^5 ≤ C*(localExceptions V 5 H).card ∧
      (localExceptions V 5 H).card ≤ (localExceptions V 7 H).card ∧
      (localExceptions V 7 H).card ≤ C*H^5 := by
  obtain ⟨A,a,f⟩ := localLower V hv mem
  obtain ⟨B,D,_,g⟩ := TraceSeven.Projective.sharp
  refine ⟨A+B,max A D,by omega,fun H h => ?_⟩
  obtain ⟨l,r⟩ := max_le_iff.mp h
  have sub : sliceCount V H ⊆ localExceptions V 5 H := by
    intro i hi
    obtain ⟨p,t,_⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨p,t⟩
  exact ⟨(f H l).trans (Nat.mul_le_mul (by omega) (card_le_card sub)),
    card_le_card (degreeInclusion V H),
    (card_filter_le _ _).trans ((g H r).2.trans (Nat.mul_le_mul_right _ (by omega)))⟩

theorem globalSharp :
    ∃ C H₀ : ℕ, 0 < C ∧ ∀ H ≥ H₀,
      H^5 ≤ C*(exceptions 5 H).card ∧
      (exceptions 5 H).card ≤ (exceptions 7 H).card ∧
      (exceptions 7 H).card ≤ C*H^5 := by
  simpa [localExceptions] using localSharp Set.univ isOpen_univ (Set.mem_univ _)
#print axioms localSharp
#print axioms globalSharp
#print axioms LowRad.sharp
#print axioms FixedMass.geometric
end
end HalfMass
