import QuadSurface
open HeightDet Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

structure Model (k : ℕ) where
  g : Polynomial Grid
  cert : GridModel (family k) g
  E : ℕ
  A : ℕ
  D : ℕ

def LowCensus {k : ℕ} (m : Model k) (H R : ℕ) :=
  ∃ t : Idx → ℕ, R = (∑ i ∈ slices H, t i) ∧
    ∀ i ∈ slices H, ∃ S n C fs,
      SurfaceData k H m.E m.A m.D m.g i S n C ∧ LowList S n C fs (planeCostD k m.E m.D) ∧
      t i = (lowUnion S C fs).card

theorem oneCensus {k : ℕ} (pos : 1 ≤ k) (small : k ≤ 3) :
    ∃ (m : Model k) (B H₀ : ℕ), ∀ H ≥ H₀,
      ∃ R, LowCensus m H R ∧ total k H ≤ R + B*H^5 := by
  obtain ⟨g,E,A,D,H₀,h,v⟩ := surfaces pos small
  let d := planeCostD k E D
  let B := highRate k A d
  refine ⟨⟨g,h,E,A,D⟩,B,max H₀ (startCurve (d+d)^18),fun H big => ?_⟩
  obtain ⟨u,l⟩ := max_le_iff.mp big
  have step (i : Idx) (hi : i ∈ slices H) :
      ∃ r : ℕ, (dots k i).card ≤ r + B*H ∧
        ∃ S n C fs, SurfaceData k H E A D g i S n C ∧ LowList S n C fs d ∧
        r = (lowUnion S C fs).card := by
    obtain ⟨S,n,C,w⟩ := v H u i hi
    obtain ⟨fs,f,b⟩ := w.splitLow rfl l
    exact ⟨_,b,S,n,C,fs,w,f,rfl⟩
  choose! t a b using step
  refine ⟨_,⟨t,rfl,b⟩,?_⟩
  unfold total
  apply (sum_le_sum a).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_right _ (slicesSize H)).trans
  exact le_of_eq (by ring)

theorem lowReduction :
    ∃ (m₁ : Model 1) (m₂ : Model 2) (m₃ : Model 3) (B H₀ : ℕ),
    ∀ H ≥ H₀, ∃ R₁ R₂ R₃, LowCensus m₁ H R₁ ∧ LowCensus m₂ H R₂ ∧ LowCensus m₃ H R₃ ∧
      (HalfMass.exceptions 7 H).card ≤ R₁ + R₂ + R₃ + B*H^5 := by
  obtain ⟨m,a,x,u⟩ := oneCensus (k := 1) (by decide) (by decide)
  obtain ⟨p,b,y,v⟩ := oneCensus (k := 2) (by decide) (by decide)
  obtain ⟨q,c,z,w⟩ := oneCensus (k := 3) (by decide) (by decide)
  refine ⟨m,p,q,cost + 3*excluded.totalDegree + a+b+c,max x (max y z),fun H h => ?_⟩
  obtain ⟨r,hr,ur⟩ := u H (by omega)
  obtain ⟨s,hs,vs⟩ := v H (by omega)
  obtain ⟨t,ht,wt⟩ := w H (by omega)
  refine ⟨r,s,t,hr,hs,ht,?_⟩
  have e := totalBound H
  simp only [add_mul] at e ⊢
  omega
#print axioms lowReduction
end
end TraceSeven
