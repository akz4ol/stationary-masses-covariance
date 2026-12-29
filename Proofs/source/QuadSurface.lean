import RichPatch
import GridSurface
open HeightDet Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
def planeCostD (k E D : ℕ) := (Nat.choose 7 k + 6)*max D (cutoff E)
def highRate (k A d : ℕ) := overhead A * Nat.choose 7 k * (2*d) * richCost d * 2^18
def lowUnion (S : Finset Triple) (C : Finset Patch) (fs : Patch → Finset Q2) :=
  C.biUnion fun r => lowPart S r (fs r)

def LowList (S : Finset Triple) (n : ℕ) (C : Finset Patch) (fs : Patch → Finset Q2) (d : ℕ) :=
  ∀ r ∈ C, (fs r).card ≤ 2*d ∧ ∀ F ∈ fs r, Component F d ∧ rich S n r F

theorem SurfaceData.splitLow {k H E A D : ℕ} {g : Polynomial Grid} {i : Idx}
    {S : Finset Triple} {n : ℕ} {C : Finset Patch} (w : SurfaceData k H E A D g i S n C)
    {d : ℕ} (e : planeCostD k E D = d) (large : startCurve (d+d)^18 ≤ H) :
    ∃ fs, LowList S n C fs d ∧
      (dots k i).card ≤ (lowUnion S C fs).card + highRate k A d * H := by
  have hn : startCurve (d+d) ≤ n := le_of_not_gt fun z =>
    (Nat.pow_lt_pow_left z (by decide : 18 ≠ 0)).not_ge (large.trans w.scale.1)
  have box : boxOK S n := by
    intro u hu
    obtain ⟨x,y,z,t⟩ := w.ready.1 _ hu
    have v : (H:ℤ) ≤ (n:ℤ)^18 := by exact_mod_cast w.scale.1
    exact ⟨x,y.trans v,z,t.trans v⟩
  have step (r) (hr : r ∈ C) : ∃ T : Finset Q2, T.card ≤ 2*d ∧
      (∀ F ∈ T, Component F d ∧ rich S n r F) ∧
      (S.filter (onCurve r.1 r.2) \ lowPart S r T).card ≤ 2*d*(richCost d*n^4) := by
    obtain ⟨p,b,_,nz,t⟩ := w.cuts _ hr
    change LineBound r.2.2 (planeCostD k E D) at t
    rw [e] at t
    exact splitRich (g := r) p nz t hn b box w.ready.2.1
  choose! fs a b c using step
  refine ⟨fs,fun r hr => ⟨a r hr,b r hr⟩,?_⟩
  let U := lowUnion S C fs
  have sub : S \ U ⊆ C.biUnion fun r => S.filter (onCurve r.1 r.2) \ lowPart S r (fs r) := by
    intro u hu
    obtain ⟨m,t⟩ := mem_sdiff.mp hu
    obtain ⟨r,h,v⟩ := w.cover _ m
    exact mem_biUnion.mpr ⟨r,h,mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,v⟩,
      fun q => t (mem_biUnion.mpr ⟨r,h,q⟩)⟩⟩
  have est : (S \ U).card ≤ highRate k A d * H := by
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ c).trans
    rw [smul_eq_mul]
    apply (Nat.mul_le_mul_right _ w.num).trans
    calc
      _ = overhead A * Nat.choose 7 k * (2*d) * richCost d * n^18 := by ring
      _ ≤ _ := by
        rw [highRate,mul_assoc _ (2^18)]
        exact Nat.mul_le_mul_left _ w.scale.2
  rw [← w.count,add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right est _)
#print axioms SurfaceData.splitLow
end
end TraceSeven
