import SevenDirections
open Matrix Finset
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n)

/-- Support and tangent candidates can never lie strictly below minus one. -/
theorem endpoint_floor {c : ℝ} (h : c ∈ C.tangentRoots ∪ C.faceRoots) : -1 ≤ c := by
  have j (i k) : 0 ≤ C.H i k := mul_nonneg (C.positive i).le (C.nonneg i k)
  rcases h with ⟨x,hx,e,_⟩|⟨u,hu,m,v,_⟩
  · have a : ∑ i, ∑ k, C.H i k*x i^2 = C.second x := by
      simp only [← Finset.sum_mul,C.row,second,mean]
    have b : ∑ i, ∑ k, C.H i k*x k^2 = C.second x := by
      rw [sum_comm]
      have col (k) : ∑ i, C.H i k = C.π k := C.stationary k
      simp only [← Finset.sum_mul,col,second,mean]
    have d : 0 ≤ ∑ i, ∑ k, (C.H i k*x i^2+C.H i k*x k^2+2*(x i*(C.H i k*x k))) := by
      refine sum_nonneg fun i _ => sum_nonneg fun k _ => ?_
      nlinarith only [mul_nonneg (j i k) (sq_nonneg (x i+x k))]
    simp only [sum_add_distrib,← Finset.mul_sum,a,b] at d
    have l : 0 ≤ C.second x+C.second x+2*C.moment x := d
    exact le_of_mul_le_mul_right (by linarith only [l,e]) hx
  have a : 0 ≤ C.moment u := by
    unfold moment dotProduct
    refine sum_nonneg fun i _ => mul_nonneg (hu i) ?_
    change 0 ≤ ∑ k, C.H i k * u k
    exact sum_nonneg fun k _ => mul_nonneg (j i k) (hu k)
  rw [cov,m] at v
  linarith

theorem critical_below_floor (h : ¬ C.H.PosSemidef) (l : C.negativePart < -1) :
    ∃ f, C.critical C.negativePart f := by
  rcases (C.root_formula h).1 with a|a
  · exact False.elim ((not_lt_of_ge (C.endpoint_floor a)) l)
  exact a

namespace InteriorExample

def chain : Reversible 3 where
  π := ![1002/3013,1004/3013,1007/3013]
  P := !![1/1002,1000/1002,1/1002;1000/1004,2/1004,2/1004;1/1007,2/1007,1004/1007]
  positive := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]
  nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  stochastic := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]
  balance := by intro i j; fin_cases i <;> fin_cases j <;> norm_num

theorem regular : (∀ i j, 0 < chain.H i j) ∧ chain.π 0 < chain.π 1 ∧ chain.π 1 < chain.π 2 := by
  refine ⟨?_, by norm_num [chain], by change (1004:ℝ)/3013 < 1007/3013; norm_num⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [H,chain]

theorem indefinite : ¬ chain.H.PosSemidef := by
  intro h
  have r := h.dotProduct_mulVec_nonneg ![(1:ℝ),-1,0]
  norm_num [star_trivial,dotProduct,mulVec,H,chain,Fin.sum_univ_succ] at r

theorem trial : chain.negativePart ≤ -210880145/208840344 := by
  have h := chain.minimum_valid ![1/2,4,1] (by intro i; fin_cases i <;> norm_num)
  generalize chain.negativePart = q at h ⊢
  norm_num [cov,moment,loss,harmonic,reciprocal,mean,dotProduct,mulVec,H,chain,
    Fin.sum_univ_succ] at h
  linarith

theorem interior :
    chain.negativePart < -1 ∧ chain.negativePart ∉ chain.tangentRoots ∪ chain.faceRoots ∧
      ∃ g, chain.septic g = 0 ∧ chain.mean g = 0 ∧ chain.second g = 1 ∧ chain.third g ≠ 0 ∧
        (∀ i, g i < chain.recoveryMean g) ∧ chain.critical chain.negativePart (chain.recover g) := by
  have h : chain.negativePart < -1 := lt_of_le_of_lt trial (by norm_num)
  have n : chain.negativePart ∉ chain.tangentRoots ∪ chain.faceRoots :=
    fun e => (not_lt_of_ge (chain.endpoint_floor e)) h
  exact ⟨h,n,Or.resolve_left (chain.septic_formula indefinite).1 n⟩

#print axioms endpoint_floor
#print axioms critical_below_floor
#print axioms regular
#print axioms indefinite
#print axioms trial
#print axioms interior
end InteriorExample
end
end PhyLean.Reversible
