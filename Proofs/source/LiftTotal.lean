import LiftSlice
open HeightDet HeightDet.LiftWeight Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k H R : ℕ} {m : Model k}
def DenseSlice (m : Model k) (H : ℕ) (i : Idx) (x : ℕ) :=
  ∃ S n C fs M,
    SurfaceData k H m.E m.A m.D m.g i S n C ∧ LowList S n C fs (planeCostD k m.E m.D) ∧
    (∀ r ∈ C, ∀ F ∈ fs r, surviving S n r F ∧ paths (locus S r F) n) ∧
    2 ≤ M ∧ n ≤ M^4 ∧ M^4 ≤ 16*n ∧
    x = (remSet (input m.g i) S C fs n M).card

def DenseCensus (m : Model k) (H R : ℕ) :=
  ∃ t : Idx → ℕ, R = (∑ i ∈ slices H, t i) ∧ ∀ i ∈ slices H, DenseSlice m H i (t i)
def Model.budget (m : Model k) :=
  sliceCost k m.g.natDegree m.E m.A m.D (planeCostD k m.E m.D)

theorem ArcCensus.reduce (w : ArcCensus m H R) (h : ((startPath m.E)^4)^18 ≤ H) :
    ∃ T, DenseCensus m H T ∧ R ≤ T + m.budget*H^5 := by
  obtain ⟨t,rfl,v⟩ := w
  have step (i) (hi : i ∈ slices H) :
      ∃ x, DenseSlice m H i x ∧ t i ≤ x + m.budget*H := by
    obtain ⟨S,n,C,fs,u,l,s,c⟩ := v i hi
    have hn : (startPath m.E)^4 ≤ n := le_of_not_gt fun z =>
      (Nat.pow_lt_pow_left z (by decide : 18 ≠ 0)).not_ge (h.trans u.scale.1)
    obtain ⟨M,p,q,b,j⟩ := liftScale hn
    rw [c]
    exact ⟨_,⟨S,n,C,fs,M,u,l,s,p,q,b,rfl⟩,u.reducePaths l
      (fun r hr F hf => (s r hr F hf).2) p q b j⟩
  choose! a b c using step
  refine ⟨_,⟨a,rfl,b⟩,?_⟩
  apply (sum_le_sum c).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_right _ (slicesSize H)).trans
  exact le_of_eq (by ring)

theorem denseReduction :
    ∃ (m₁ : Model 1) (m₂ : Model 2) (m₃ : Model 3) (B H₀ : ℕ),
    ∀ H ≥ H₀, ∃ R₁ R₂ R₃, DenseCensus m₁ H R₁ ∧ DenseCensus m₂ H R₂ ∧
      DenseCensus m₃ H R₃ ∧ (HalfMass.exceptions 7 H).card ≤ R₁ + R₂ + R₃ + B*H^5 := by
  obtain ⟨a,b,c,d,e,t⟩ := arcReduction
  refine ⟨a,b,c,d+a.budget+b.budget+c.budget,max e (max (((startPath a.E)^4)^18)
    (max (((startPath b.E)^4)^18) (((startPath c.E)^4)^18))),fun H h => ?_⟩
  obtain ⟨x,y⟩ := max_le_iff.mp h
  obtain ⟨r,s,u,i,j,l,q⟩ := t H x
  obtain ⟨v,z⟩ := max_le_iff.mp y
  obtain ⟨z₁,z₂⟩ := max_le_iff.mp z
  obtain ⟨R₁,h₁,p₁⟩ := i.reduce v
  obtain ⟨R₂,h₂,p₂⟩ := j.reduce z₁
  obtain ⟨R₃,h₃,p₃⟩ := l.reduce z₂
  refine ⟨R₁,R₂,R₃,h₁,h₂,h₃,?_⟩
  rw [add_mul,add_mul,add_mul]
  omega
#print axioms denseReduction
end
end TraceSeven
