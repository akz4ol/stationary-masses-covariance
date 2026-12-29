import PathSeptic
open HeightDet HeightDet.LiftWeight Finset NormCount
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {k H n M : ℕ} {m : Model k} {i : Idx} {S : Finset Triple}
def fails (i : Idx) (w : Arc) := (septic i w).natDegree ≠ 7 ∨ ¬Irreducible (septic i w)
def exceptionalPath (m : Model k) (i : Idx) (S : Finset Triple) (r : Patch)
    (n M : ℕ) (u : Triple) :=
  ∃ (w : Arc) (b e t : ℕ), shape n r w b e t ∧ fails i (expandArc r w) ∧
    u ∈ markedCrowd (input m.g i) S r w n e b ∧
    M^t < (markedCrowd (input m.g i) S r w n e b).card

theorem denseFails (pos : 0 < k) (ks : k ≤ 3) (di : i.1 ≠ 0)
    (a : Ready (input m.g i) H m.E m.A S) {r : Patch} {u : Triple}
    (d : dense (input m.g i) S r n M u) : exceptionalPath m i S r n M u := by
  obtain ⟨w,b,e,t,s,h,l⟩ := d
  refine ⟨w,b,e,t,s,?_,h,l⟩
  obtain ⟨f,j,_,c,v⟩ := mem_filter.mp h
  have g := (a.2.2.2 _ (mem_filter.mp f).1).1
  by_cases z : (septic i (expandArc r w)).natDegree = 7
  swap
  · exact Or.inl z
  have bs : b ≤ 3 := by rcases s with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  right
  apply markedSeptic m.cert di pos ks bs v _ z
  rw [restrictEval,c]
  exact g

theorem DenseSlice.support {x : ℕ} (w : DenseSlice m H i x) (hi : i ∈ slices H)
    (pos : 0 < k) (ks : k ≤ 3) :
    ∃ S n C M, ∃ T : Finset Triple, T.card = x ∧ T ⊆ S ∧
      SurfaceData k H m.E m.A m.D m.g i S n C ∧
      2 ≤ M ∧ n ≤ M^4 ∧ M^4 ≤ 16*n ∧
      ∀ u ∈ T, ∃ r ∈ C, exceptionalPath m i S r n M u := by
  obtain ⟨S,n,C,fs,M,w,_,_,a,b,c,rfl⟩ := w
  have di : i.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp
    (mem_product.mp (mem_filter.mp hi).1).1).1
  refine ⟨S,n,C,M,_,rfl,?_,w,a,b,c,?_⟩
  · intro u hu
    obtain ⟨_,r,_,o,_⟩ := mem_filter.mp hu
    exact (mem_filter.mp o).1
  intro u hu
  obtain ⟨_,r,hr,_,d⟩ := mem_filter.mp hu
  exact ⟨r,hr,denseFails pos ks di w.ready d⟩
#print axioms DenseSlice.support
end
end TraceSeven
