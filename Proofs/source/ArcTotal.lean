import ArcPatch
open HeightDet Finset
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000
def ArcCensus {k : ℕ} (m : Model k) (H R : ℕ) :=
  ∃ t : Idx → ℕ, R = (∑ i ∈ slices H, t i) ∧
    ∀ i ∈ slices H, ∃ S n C fs,
      SurfaceData k H m.E m.A m.D m.g i S n C ∧ LowList S n C fs (planeCostD k m.E m.D) ∧
      (∀ r ∈ C, ∀ F ∈ fs r, surviving S n r F ∧ paths (locus S r F) n) ∧
      t i = (lowUnion S C fs).card

theorem SpecialCensus.arcs {k H R : ℕ} {m : Model k} (w : SpecialCensus m H R)
    (large : 2^18 ≤ H) : ArcCensus m H R := by
  obtain ⟨t,e,v⟩ := w
  refine ⟨t,e,fun i hi => ?_⟩
  obtain ⟨S,n,C,fs,u,l,s,c⟩ := v i hi
  refine ⟨S,n,C,fs,u,l,?_,c⟩
  intro r hr F hf
  have a := s r hr F hf
  exact ⟨a,u.paths large hr a ((l r hr).2 F hf).2⟩

theorem arcReduction :
    ∃ (m₁ : Model 1) (m₂ : Model 2) (m₃ : Model 3) (B H₀ : ℕ),
    ∀ H ≥ H₀, ∃ R₁ R₂ R₃, ArcCensus m₁ H R₁ ∧ ArcCensus m₂ H R₂ ∧
      ArcCensus m₃ H R₃ ∧ (HalfMass.exceptions 7 H).card ≤ R₁ + R₂ + R₃ + B*H^5 := by
  obtain ⟨a,b,c,d,e,t⟩ := specialReduction
  refine ⟨a,b,c,d,max e (2^18),fun H h => ?_⟩
  obtain ⟨x,y⟩ := max_le_iff.mp h
  obtain ⟨r,s,u,i,j,k,q⟩ := t H x
  exact ⟨r,s,u,i.arcs y,j.arcs y,k.arcs y,q⟩
#print axioms arcReduction
end
end TraceSeven
