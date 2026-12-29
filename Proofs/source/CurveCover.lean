import Tiles
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
variable {p H E d : ℕ} [Fact p.Prime] {P : Bi[X]}
abbrev Triple := (ℤ × ℤ) × ℤ
def eligible (P : Bi[X]) (H E : ℕ) (u : Triple) :=
  (fiber P u.1.1 u.1.2).eval u.2 = 0 ∧ |u.1.1| ≤ H ∧ |u.1.2| ≤ H ∧ |u.2| ≤ (H:ℤ)^E
def bucket (p : ℕ) (u : Triple) := residue p u.1.1 u.1.2 u.2
def onCurve (p : ℕ) (g : Tile p × Q2) (u : Triple) :=
  bucket p u = g.1 ∧ ratPair u.1.1 u.1.2 g.2 = 0

theorem curveCover (ok : Admissible P d) (h : H^7 ≤ p^18)
    (large : Nat.factorial (Fintype.card (Rows (cutoff E))) ≤ H)
    (S : Finset Triple) (good : ∀ u ∈ S, eligible P H E u) :
    ∃ C : Finset (Tile p × Q2), C.card ≤ p^2 * P.natDegree ∧
      (∀ g ∈ C, g.2 ≠ 0 ∧ LineBound g.2 (((rat P).natDegree+6)*max d (cutoff E))) ∧
      ∀ u ∈ S, (((fiber P u.1.1 u.1.2).derivative.eval u.2 : ℤ) : ZMod p) ≠ 0 →
        ∃ g ∈ C, onCurve p g u := by
  have step (t : ↥(tiles P p)) :
      ∃ G : Q2, G ≠ 0 ∧ LineBound G (((rat P).natDegree+6)*max d (cutoff E)) ∧
        ∀ u ∈ S, bucket p u = t.val → ratPair u.1.1 u.1.2 G = 0 := by
    let T := S.filter fun u => bucket p u = t.val
    have mem (u : ↥T) := (mem_filter.mp u.property)
    have eq (u : ↥T) : residue p u.val.1.1 u.val.1.2 u.val.2 = t.val := (mem u).2
    have a (u : ↥T) := good u.val (mem u).1
    obtain ⟨G,n,b,e⟩ := localCurve (S := ↥T) (p := p) (E := E) ok
      (fun u => u.val.1.1) (fun u => u.val.1.2) (fun u => u.val.2)
      t.val.1.1.val t.val.1.2.val t.val.2.val
      (((reduced P t.val.1).derivative.eval t.val.2)⁻¹).val
      (fun u => (a u).1)
      (fun u => residueDiv (congrArg (fun z => z.1.1) (eq u)))
      (fun u => residueDiv (congrArg (fun z => z.1.2) (eq u)))
      (fun u => Int.ModEq.symm (Int.modEq_iff_dvd.mpr (residueDiv (congrArg Prod.snd (eq u)))))
      (fun u => tileInv t.property (eq u)) (Fact.out : p.Prime).one_lt h large
      (fun u => (a u).2)
    exact ⟨G,n,b,fun u hu he => e ⟨u,mem_filter.mpr ⟨hu,he⟩⟩⟩
  choose G n b e using step
  let f (t : ↥(tiles P p)) := (t.val,G t)
  refine ⟨univ.image f,card_image_le.trans ?_,?_,?_⟩
  · simpa using (fewTiles (p := p) P)
  · intro g hg
    obtain ⟨t,_,rfl⟩ := mem_image.mp hg
    exact ⟨n t,b t⟩
  · intro u hu hz
    let t : ↥(tiles P p) := ⟨bucket p u,inTiles (good u hu).1 hz⟩
    exact ⟨f t,mem_image_of_mem _ (mem_univ t),rfl,e t u hu rfl⟩
#print axioms curveCover
end
end HeightDet
