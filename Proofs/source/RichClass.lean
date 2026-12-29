import LineCross
import RichPatch
open Polynomial Finset NormCount
namespace HeightDet
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def thresholdNorm := max 720 (NormCount.cost 620)
def locus (S : Finset Triple) (g : Patch) (F : Q2) :=
  (S.filter (inPart g F)).image (shrink g.1)

def surviving (S : Finset Triple) (n : ℕ) (g : Patch) (F : Q2) :=
  (∃ a : Straight, shortVec n a.a a.b ∧ ∀ p : Pair, ratPair p.1 p.2 F = 0 → a.on p) ∨
  (∃ f : Form, f.det ≠ 0 ∧ NormCount.bounded f n ∧ f.parabolic ∧ ∀ p ∈ locus S g F, f.on p)

theorem classify {F : Q2} {n d : ℕ} {S : Finset Triple} {g : Patch}
    (h : rich S n g F) (hf : Component F d) (hp : n^7 < g.1)
    (hn : thresholdNorm ≤ n) (box : boxOK S n) (one : Set.InjOn Prod.fst (↑S : Set Triple)) :
    surviving S n g F := by
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  let T := S.filter (inPart g F)
  let V := locus S g F
  have sub (u) (hu : u ∈ T) := mem_filter.mp hu
  have inj : Set.InjOn (shrink g.1) (↑T : Set Triple) := by
    intro u hu v hv e
    exact one (sub u hu).1 (sub v hv).1 (shrinkInj (g := g) (sub u hu).2.1 (sub v hv).2.1 e)
  have many : 3*n^4 < V.card := by
    unfold V locus
    rw [card_image_of_injOn inj]
    exact h.2
  have pts : ∀ p ∈ V, |p.1| ≤ (n:ℤ)^11 ∧ |p.2| ≤ (n:ℤ)^11 ∧ ratPair p.1 p.2 F = 0 := by
    intro p hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨x,y,z,w⟩ := box u (sub u hu).1
    exact ⟨shrinkBound hp x y,shrinkBound hp z w,(sub u hu).2.2⟩
  obtain ⟨f,k,l,s,w⟩ := exceptionalShape a b h.1 hf.irr.ne_zero pts many
  rcases Form.split k s V (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) many)) w with
    t|⟨r,q,m⟩
  · exact .inr ⟨f,k,l,t,w⟩
  have big : 32 < V.card := by
    have j : n ≤ n^4 := Nat.le_self_pow (by decide) n
    omega
  obtain ⟨u,z⟩ := oneLine ⟨hf.irr,h.1.1⟩ V big (fun p hp => (pts p hp).2.2) r q m
  refine .inl ⟨u,?_,z⟩
  apply direction (c := (u.c:ℚ)) h hp (by omega) box one
  · exact_mod_cast u.nonzero
  intro x y e
  have t := z (x,y) e
  change u.a*x + u.b*y = u.c at t
  exact_mod_cast t
#print axioms classify
end
end HeightDet
