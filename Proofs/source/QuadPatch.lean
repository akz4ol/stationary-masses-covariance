import ShearCount
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {S : Finset Triple} {n d : ℕ} {g : Patch}

def inPart (g : Patch) (F : Q2) (u : Triple) :=
  onCurve g.1 g.2 u ∧ ratPair (shrink g.1 u).1 (shrink g.1 u).2 F = 0

theorem highPart {F : Q2} (h : Component F d) (hi : ¬quad F)
    (hn : startCurve (d+d) ≤ n) (hp : n^7 < g.1) (box : boxOK S n)
    (one : Set.InjOn Prod.fst (↑S : Set Triple)) :
    (S.filter (inPart g F)).card ≤ fullCost d * n^4 := by
  let T := S.filter (inPart g F)
  have sub (u) (hu : u ∈ T) := mem_filter.mp hu
  have inj : Set.InjOn (shrink g.1) (↑T : Set Triple) := by
    intro u hu v hv e
    exact one (sub u hu).1 (sub v hv).1 (shrinkInj (g := g) (sub u hu).2.1 (sub v hv).2.1 e)
  change T.card ≤ _
  rw [← card_image_of_injOn inj]
  apply highCount h hi hn
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨x,y,z,w⟩ := box u (sub u hu).1
  exact ⟨shrinkBound hp x y,shrinkBound hp z w,(sub u hu).2.2⟩

def lowPart (S : Finset Triple) (g : Patch) (T : Finset Q2) :=
  S.filter fun u => ∃ F ∈ T, inPart g F u

theorem splitPatch (prime : g.1.Prime) (nz : g.2.2 ≠ 0) (h : LineBound g.2.2 d)
    (hn : startCurve (d+d) ≤ n) (hp : n^7 < g.1) (box : boxOK S n)
    (one : Set.InjOn Prod.fst (↑S : Set Triple)) :
    ∃ T : Finset Q2, T.card ≤ 2*d ∧ (∀ F ∈ T, Component F d ∧ quad F) ∧
      (S.filter (onCurve g.1 g.2) \ lowPart S g T).card ≤ 2*d*(fullCost d*n^4) := by
  obtain ⟨U,t,a,b⟩ := patchFactors prime nz h
  let T := U.filter quad
  let V := U.filter fun F => ¬quad F
  refine ⟨T,(card_filter_le _ _).trans t,fun F hf => ⟨a _ (mem_filter.mp hf).1,
    (mem_filter.mp hf).2⟩,?_⟩
  have sub : S.filter (onCurve g.1 g.2) \ lowPart S g T ⊆
      V.biUnion fun F => S.filter (inPart g F) := by
    intro u hu
    obtain ⟨m,e⟩ := mem_sdiff.mp hu
    obtain ⟨r,s⟩ := mem_filter.mp m
    obtain ⟨F,l,w⟩ := b u s
    have ne : ¬quad F := fun q => e (mem_filter.mpr ⟨r,F,mem_filter.mpr ⟨l,q⟩,s,w⟩)
    exact mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨l,ne⟩,mem_filter.mpr ⟨r,s,w⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (fullCost d*n^4) (fun F hf =>
    highPart (a _ (mem_filter.mp hf).1) (mem_filter.mp hf).2 hn hp box one)).trans
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans t)
#print axioms splitPatch
end
end HeightDet
