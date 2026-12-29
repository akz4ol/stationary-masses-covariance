import SimpleTrace
open Polynomial Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {p Q : F[X]} {k : ℕ}
local instance spT (p : F[X]) : Fact ((p.map (algebraMap F p.SplittingField)).Splits) :=
  ⟨SplittingField.splits _⟩

theorem moveOne (h : Irreducible p) (e : enum p) (i j : Seven) :
    ∃ (σ : p.SplittingField ≃ₐ[F] p.SplittingField) (g : G),
      g i = j ∧ ∀ t, σ (label e t) = label e (g t) := by
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have tr := Gal.galAction_isPretransitive p p.SplittingField h
  obtain ⟨a,b⟩ := tr.exists_smul_eq (e.symm i) (e.symm j)
  obtain ⟨σ,rfl⟩ := Gal.restrict_surjective p p.SplittingField a
  let g := e.symm.trans ((Gal.galActionHom p p.SplittingField
    (Gal.restrict p p.SplittingField σ)).trans e)
  refine ⟨σ,g,?_,?_⟩
  · change e (Gal.restrict p p.SplittingField σ • e.symm i) = j
    rw [b,Equiv.apply_symm_apply]
  intro t
  simp only [label,map_neg,map_mul,σ.commutes,g,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [← Gal.restrict_smul (p := p) σ (e.symm t)]
  rfl

theorem moveValue {E : Type} [Field E] [Algebra F E] (σ : E ≃ₐ[F] E)
    {z : Seven → E} {g : G} (h : ∀ i, σ (z i) = z (g i)) (s : Finset Seven) :
    σ (value z s) = value z (s.map g.toEmbedding) := by
  rw [value,value,map_sum,sum_map]
  exact sum_congr rfl fun i _ => h i

theorem traceDeg (h : Irreducible p) (d : p.natDegree = 7) (e : enum p)
    (kpos : 0 < k) (nz : Q ≠ 0) {s : Finset Seven} (hs : s ∈ subsets k)
    (r : aeval (value (label e) s) Q = 0)
    (v : aeval (value (label e) s) (normalized k p).derivative ≠ 0) :
    7 ≤ Q.natDegree*k := by
  obtain ⟨i,hi⟩ := card_pos.mp (kpos.trans_eq ((member _ _).mp hs).symm)
  let f := algebraMap F p.SplittingField
  rw [← natDegree_map (f := f) (p := Q)]
  apply relativeBound (z := label e) (Polynomial.map_ne_zero nz)
  intro j
  obtain ⟨σ,g,b,w⟩ := moveOne h e i j
  refine ⟨s.map g.toEmbedding,(member _ _).mpr (by rw [card_map]; exact (member _ _).mp hs),
    mem_map.mpr ⟨i,hi,b⟩,?_,?_⟩
  · rw [← moveValue σ w,eval_map,← aeval_def,aeval_algHom_apply,r,map_zero]
  have l : (normalized k p).map f = ∏ t ∈ subsets k, (X-C (value (label e) t)) := by
    rw [normalized,eqMap,splitEq k _ (labelProd d e)]
  rw [← l,← moveValue σ w,derivative_map,eval_map,← aeval_def,aeval_algHom_apply]
  exact (map_ne_zero_iff _ σ.injective).mpr v
#print axioms traceDeg
end
end TraceSeven
