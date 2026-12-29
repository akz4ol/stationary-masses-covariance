import LineMany
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {S : Finset Triple} {n d : ℕ} {g : Patch}
def rich (S : Finset Triple) (n : ℕ) (g : Patch) (F : Q2) :=
  quad F ∧ 3*n^4 < (S.filter (inPart g F)).card

theorem direction {F : Q2} (h : rich S n g F) (hp : n^7 < g.1) (hn : 1 ≤ n)
    (box : boxOK S n) (one : Set.InjOn Prod.fst (↑S : Set Triple))
    {a b c : ℚ} (nz : a ≠ 0 ∨ b ≠ 0)
    (lin : ∀ x y : ℤ, ratPair x y F = 0 → a*x+b*y = c) : shortVec n a b := by
  let T := S.filter (inPart g F)
  have sub (u) (hu : u ∈ T) := mem_filter.mp hu
  have inj : Set.InjOn (shrink g.1) (↑T : Set Triple) := by
    intro u hu v hv e
    exact one (sub u hu).1 (sub v hv).1 (shrinkInj (g := g) (sub u hu).2.1 (sub v hv).2.1 e)
  apply richLine (c := c) nz hn (T.image (shrink g.1))
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨x,y,z,w⟩ := box u (sub u hu).1
    exact ⟨shrinkBound hp x y,shrinkBound hp z w,lin _ _ (sub u hu).2.2⟩
  rw [card_image_of_injOn inj]
  exact h.2

def richCost (d : ℕ) := fullCost d + 3

theorem leftover {F : Q2} (h : Component F d) (hi : ¬rich S n g F)
    (hn : startCurve (d+d) ≤ n) (hp : n^7 < g.1) (box : boxOK S n)
    (one : Set.InjOn Prod.fst (↑S : Set Triple)) :
    (S.filter (inPart g F)).card ≤ richCost d * n^4 := by
  by_cases q : quad F
  · exact (le_of_not_gt fun w => hi ⟨q,w⟩).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  exact (highPart h q hn hp box one).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

theorem splitRich (prime : g.1.Prime) (nz : g.2.2 ≠ 0) (h : LineBound g.2.2 d)
    (hn : startCurve (d+d) ≤ n) (hp : n^7 < g.1) (box : boxOK S n)
    (one : Set.InjOn Prod.fst (↑S : Set Triple)) :
    ∃ T : Finset Q2, T.card ≤ 2*d ∧ (∀ F ∈ T, Component F d ∧ rich S n g F) ∧
      (S.filter (onCurve g.1 g.2) \ lowPart S g T).card ≤ 2*d*(richCost d*n^4) := by
  obtain ⟨U,t,a,b⟩ := patchFactors prime nz h
  let T := U.filter (rich S n g)
  let V := U.filter fun F => ¬rich S n g F
  refine ⟨T,(card_filter_le _ _).trans t,fun F hf => ⟨a _ (mem_filter.mp hf).1,
    (mem_filter.mp hf).2⟩,?_⟩
  have sub : S.filter (onCurve g.1 g.2) \ lowPart S g T ⊆
      V.biUnion fun F => S.filter (inPart g F) := by
    intro u hu
    obtain ⟨m,e⟩ := mem_sdiff.mp hu
    obtain ⟨r,s⟩ := mem_filter.mp m
    obtain ⟨F,l,w⟩ := b u s
    have ne : ¬rich S n g F := fun q => e (mem_filter.mpr ⟨r,F,mem_filter.mpr ⟨l,q⟩,s,w⟩)
    exact mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨l,ne⟩,mem_filter.mpr ⟨r,s,w⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (richCost d*n^4) (fun F hf =>
    leftover (a _ (mem_filter.mp hf).1) (mem_filter.mp hf).2 hn hp box one)).trans
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans t)
#print axioms splitRich
end
end HeightDet
