import CurveCover
import Primes
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
abbrev Patch := Σ p : ℕ, Tile p × Q2
def slope (P : Bi[X]) (u : Triple) :=
  (fiber P u.1.1 u.1.2).derivative.eval u.2
def overhead (A : ℕ) := (3*A+1) * (2^(3*A+1))^2

theorem allSimple {H E A d n : ℕ} {P : Bi[X]}
    (ok : Admissible P d) (hn : 0 < n) (h : H ≤ n^18)
    (large : Nat.factorial (Fintype.card (Rows (cutoff E))) ≤ H)
    (S : Finset Triple) (good : ∀ u ∈ S, eligible P H E u)
    (regular : ∀ u ∈ S, slope P u ≠ 0 ∧ (slope P u).natAbs ≤ H^A) :
    ∃ C : Finset Patch, C.card ≤ overhead A * P.natDegree * n^14 ∧
      (∀ g ∈ C, g.1.Prime ∧ n^7 < g.1 ∧ g.1 ≤ 2^(3*A+1)*n^7 ∧
        g.2.2 ≠ 0 ∧ LineBound g.2.2 (((rat P).natDegree+6)*max d (cutoff E))) ∧
      ∀ u ∈ S, ∃ g ∈ C, onCurve g.1 g.2 u := by
  obtain ⟨s,card,e⟩ := HeightCount.primes (n^7) (3*A+1) (by positivity)
  have chooseP (u : Triple) (hu : u ∈ S) : ∃ p ∈ s, (slope P u : ZMod p) ≠ 0 := by
    apply HeightCount.avoid card e (regular u hu).1
    apply (regular u hu).2.trans
    apply (Nat.pow_le_pow_left h A).trans
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hn (by omega)
  have pick (p : ↥s) :
      ∃ C : Finset (Tile p.val × Q2), C.card ≤ p.val^2 * P.natDegree ∧
      (∀ g ∈ C, g.2 ≠ 0 ∧ LineBound g.2 (((rat P).natDegree+6)*max d (cutoff E))) ∧
      ∀ u ∈ S, (slope P u : ZMod p.val) ≠ 0 → ∃ g ∈ C, onCurve p.val g u := by
    have : Fact p.val.Prime := ⟨(e p p.property).1⟩
    apply curveCover ok _ large S good
    have a := Nat.pow_le_pow_left h 7
    rw [← pow_mul,mul_comm 18, pow_mul] at a
    exact a.trans (Nat.pow_le_pow_left (e p p.property).2.1.le _)
  choose F sz prop cover using pick
  let pack (p : ↥s) := (F p).image (fun g => Sigma.mk (β := fun q => Tile q × Q2) p.val g)
  refine ⟨univ.biUnion pack,?_,?_,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _p : ↥s, (2^(3*A+1)*n^7)^2 * P.natDegree := by
        apply sum_le_sum
        intro p _
        exact card_image_le.trans ((sz p).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (e p p.property).2.2 _)))
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_coe,card,smul_eq_mul,overhead]; ring
  · intro g hg
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hg
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact ⟨(e p p.property).1,(e p p.property).2.1,(e p p.property).2.2,prop p v hv⟩
  · intro u hu
    obtain ⟨p,hp,hz⟩ := chooseP u hu
    obtain ⟨v,hv,w⟩ := cover ⟨p,hp⟩ u hu hz
    exact ⟨⟨p,v⟩,mem_biUnion.mpr ⟨⟨p,hp⟩,mem_univ _,mem_image.mpr ⟨v,hv,rfl⟩⟩,w⟩
#print axioms allSimple
end
end HeightDet
