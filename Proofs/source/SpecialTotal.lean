import RichClass
import QuadTotal
open HeightDet Finset
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000
def SpecialCensus {k : ℕ} (m : Model k) (H R : ℕ) :=
  ∃ t : Idx → ℕ, R = (∑ i ∈ slices H, t i) ∧
    ∀ i ∈ slices H, ∃ S n C fs,
      SurfaceData k H m.E m.A m.D m.g i S n C ∧ LowList S n C fs (planeCostD k m.E m.D) ∧
      (∀ r ∈ C, ∀ F ∈ fs r, surviving S n r F) ∧ t i = (lowUnion S C fs).card

theorem LowCensus.narrow {k H R : ℕ} {m : Model k} (w : LowCensus m H R)
    {N : ℕ} (lower : thresholdNorm ≤ N) (big : N^18 ≤ H) : SpecialCensus m H R := by
  obtain ⟨t,e,v⟩ := w
  refine ⟨t,e,fun i hi => ?_⟩
  obtain ⟨S,n,C,fs,u,l,c⟩ := v i hi
  refine ⟨S,n,C,fs,u,l,?_,c⟩
  intro r hr F hf
  have hn : N ≤ n := le_of_not_gt fun z =>
    (Nat.pow_lt_pow_left z (by decide : 18 ≠ 0)).not_ge (big.trans u.scale.1)
  have b : boxOK S n := by
    intro p hp
    obtain ⟨x,y,z,q⟩ := u.ready.1 _ hp
    have a : (H:ℤ) ≤ (n:ℤ)^18 := by exact_mod_cast u.scale.1
    exact ⟨x,y.trans a,z,q.trans a⟩
  obtain ⟨a,h⟩ := (l r hr).2 F hf
  exact classify h a (u.cuts r hr).2.1 (lower.trans hn) b u.ready.2.1

theorem specialReduction :
    ∃ (m₁ : Model 1) (m₂ : Model 2) (m₃ : Model 3) (B H₀ : ℕ),
    ∀ H ≥ H₀, ∃ R₁ R₂ R₃, SpecialCensus m₁ H R₁ ∧ SpecialCensus m₂ H R₂ ∧
      SpecialCensus m₃ H R₃ ∧ (HalfMass.exceptions 7 H).card ≤ R₁ + R₂ + R₃ + B*H^5 := by
  obtain ⟨a,b,c,d,e,t⟩ := lowReduction
  refine ⟨a,b,c,d,max e (thresholdNorm^18),fun H h => ?_⟩
  obtain ⟨x,y⟩ := max_le_iff.mp h
  obtain ⟨r,s,u,i,j,k,q⟩ := t H x
  exact ⟨r,s,u,i.narrow le_rfl y,j.narrow le_rfl y,k.narrow le_rfl y,q⟩
#print axioms specialReduction
end
end TraceSeven
