import Census
open Finset Polynomial PhyLean PhyLean.Reversible GenericSeven HilbertLocal PositiveRegion Module
namespace HeightCount
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def fullDegree (p : ℚ[X]) := p.natDegree = 7 ∧ 5040 ≤ finrank ℚ p.SplittingField
def Regular (v : Point) :=
  fullDegree (chart v) ∧ eval 1 (num v) ≠ 0 ∧ eval 0 (den v) ≠ 0

theorem recoverValue (D : Reversible 3) {v : Fin 5 → ℚ}
    (h : Regular v) (coord : algebraMap ℚ ℝ ∘ v = inputs D)
    (indef : ¬ D.H.PosSemidef) (low : D.negativePart < -1) :
    optimumS7 D.negativePart := by
  obtain ⟨f,hf⟩ := D.critical_below_floor indef low
  have hn : D.negativePart ≠ 0 := by linarith
  obtain ⟨⟨deg,sz⟩,e,w⟩ := h
  have hp : (chart v).map (algebraMap ℚ ℝ) = chart (inputs D) := by rw [maps,coord]
  have nv : D.septic (D.direction 0 1) ≠ 0 := by
    obtain ⟨p,_,ev,top⟩ := D.septic_polynomial
    have eq : (chart v).map (algebraMap ℚ ℝ) = C (D.π 2 ^ 7) * p := by
      rw [hp]
      apply Polynomial.funext
      intro s
      rw [identity,eval_mul,eval_C,ev]
    intro z
    have c : ((chart v).map (algebraMap ℚ ℝ)).coeff 7 = 0 := by
      rw [eq,coeff_C_mul,top,z,mul_zero]
    apply leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero (f := algebraMap ℚ ℝ)
      (show chart v ≠ 0 by intro e; simp [e] at deg))
    rw [leadingCoeff,natDegree_map,deg,c]
  obtain ⟨mg,sg⟩ := D.score_moments hn hf
  obtain ⟨a,s,t,kind,u,k,r⟩ := D.projective_cover mg sg (D.septic_critical hn hf)
  rcases kind with rfl|⟨rfl,rfl⟩
  · have root : aeval s (chart v) = 0 := by
      rw [aeval_def,← eval_map,hp,identity,r,mul_zero]
    have rel : aeval s (num v) = D.negativePart * aeval s (den v) := by
      rw [aeval_def,aeval_def,← eval_map,← eval_map,mapNum,mapDen,coord]
      exact link D hn hf u k
    exact (transfer deg sz (six v).1 (six v).2 e (repeated v)
      w root rel).2
  exact (nv r).elim

theorem liftWin {v : Point} (r : Regular v) (h : realPoint v ∈ region) : Wins v := by
  let F := realize (realPoint v) h
  have j := ratLaw _ h
  obtain ⟨_,ind,low,avoid,crit⟩ := PositiveRegion.interior _ h
  refine ⟨h,j,F.rat_mass j,fun i k => ⟨F.rat_transition j i k,?_⟩,low,avoid,crit,
    recoverValue F r (coords _ h).symm ind low⟩
  exact div_pos (h.2.1 i k) (h.1 i)

def obstruction : Param :=
  eval 1 (num MvPolynomial.X) * eval 0 (den MvPolynomial.X)
theorem obstruction_ne : obstruction ≠ 0 := mul_ne_zero tests.1 tests.2

theorem testEval (u : Point) : MvPolynomial.eval u obstruction =
    eval 1 (num u) * eval 0 (den u) := by
  rw [obstruction,map_mul,← eval_one_map,← eval_zero_map,mapNum,mapDen]
  simp [Function.comp_def]

def drops (H : ℕ) := (points H).filter fun v => ¬ fullDegree (chart v)
theorem reduction (W : Set U) (H : ℕ) :
    (bad W H).card ≤ (drops H).card + obstruction.totalDegree * H^5 := by
  let t := (points H).filter fun u => MvPolynomial.eval u obstruction = 0
  have sub : bad W H ⊆ drops H ∪ t := by
    intro u hu
    obtain ⟨e,f⟩ := mem_filter.mp hu
    obtain ⟨g,j⟩ := mem_filter.mp e
    by_cases a : fullDegree (chart u)
    · apply mem_union_right
      refine mem_filter.mpr ⟨g,?_⟩
      rw [testEval]
      by_contra ne
      exact f (liftWin ⟨a,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩ j.2)
    exact mem_union_left _ (mem_filter.mpr ⟨g,a⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (hypersurface obstruction_ne H) _))
#print axioms reduction
end
end HeightCount
