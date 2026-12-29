import Quotient
import Elimination
namespace PhyLean.Reversible.InteriorExample
open Matrix Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private theorem chart (s : ℝ) :
    chain.septic (chain.direction 1 s) =
    ((4150518318281809137458953114560/769330007416206273734842020990409) /
      (-28823043876957007899020507740))*chartQ s := by
  simp only [chartQ,septic,det3,row5,rhs5,second,third,mean,pairTerms,H,chain,direction,
    Fin.sum_univ_succ,Function.comp_apply,of_apply,cons_val_zero,cons_val_one,cons_val_two,
    cons_val_succ,cons_val_fin_one,vecHead,vecTail]
  ring

private theorem vertical : chain.septic (chain.direction 0 1) ≠ 0 := by
  simp only [septic,det3,row5,rhs5,second,third,mean,pairTerms,H,chain,direction,
    Fin.sum_univ_succ,Function.comp_apply,of_apply,cons_val_zero,cons_val_one,cons_val_two,
    cons_val_succ,cons_val_fin_one,vecHead,vecTail]
  norm_num

private theorem numer (s : ℝ) : chain.numerator3 (chain.direction 1 s) = num s := by
  simp [numerator3,second,mean,moment,H,chain,direction,cof,mulVec,dotProduct,
    Fin.sum_univ_succ,num,cons_val_two]
  ring

private theorem denom (s : ℝ) : delta3 (chain.direction 1 s)^2 = den s := by
  simp [delta3,cof,chain,direction,dotProduct,Fin.sum_univ_succ,den,cons_val_two]
  ring

theorem algebraic_critical {z : ℝ} {f : Fin 3 → ℝ} (hn : z ≠ 0) (hf : chain.critical z f) :
    valueP z = 0 ∧ ∃ t : ℝ, t ≠ 0 ∧
      chain.score f = fun i => t*chain.direction 1 (slope z) i := by
  obtain ⟨m,v⟩ := chain.score_moments hn hf
  obtain ⟨a,b,t,l,u,k,w⟩ := chain.projective_cover m v (chain.septic_critical hn hf)
  rcases l with rfl|⟨rfl,rfl⟩
  · have e := chain.critical_quotient hn hf u k
    rw [numer,denom] at e
    rw [chart] at w
    have h := (mul_eq_zero.mp w).resolve_left (by norm_num)
    have j := sub_eq_zero.mp (backsolve h e)
    exact ⟨eliminate h e,t,u,by rw [j]; exact k⟩
  exact (vertical w).elim

theorem polynomial_optimum : valueP chain.negativePart = 0 := by
  obtain ⟨f,hf⟩ := chain.critical_below_floor indefinite interior.1
  exact (algebraic_critical (chain.negative_sharp indefinite).1.ne hf).1

theorem improved_trial : chain.negativePart < -1019/1000 := by
  have h := chain.minimum_valid ![2959,225,598] (by intro i; fin_cases i <;> norm_num)
  generalize chain.negativePart = q at h ⊢
  norm_num [cov,moment,loss,harmonic,reciprocal,mean,dotProduct,mulVec,H,chain,
    Fin.sum_univ_succ] at h
  linarith
#print axioms algebraic_critical
#print axioms polynomial_optimum
#print axioms improved_trial
end
end PhyLean.Reversible.InteriorExample
