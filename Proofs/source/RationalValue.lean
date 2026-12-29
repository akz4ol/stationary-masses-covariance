import HilbertSet
import OpenRegion
open Polynomial PhyLean PhyLean.Reversible GenericSeven
namespace HilbertLocal
noncomputable section
set_option maxHeartbeats 3000000

def optimumS7 (q : ℝ) : Prop :=
  (minpoly ℚ q).natDegree = 7 ∧
  Nonempty ((minpoly ℚ q).Gal ≃* Equiv.Perm (Fin 7)) ∧ q ∉ solvableByRad ℚ ℝ

theorem selected (D : Reversible 3) {v : Fin 5 → ℚ}
    (h : ∀ i, sat (C (v i)) (C (base i))) (coord : algebraMap ℚ ℝ ∘ v = inputs D)
    (indef : ¬ D.H.PosSemidef) (low : D.negativePart < -1) :
    optimumS7 D.negativePart := by
  obtain ⟨f,hf⟩ := D.critical_below_floor indef low
  have hn : D.negativePart ≠ 0 := by linarith
  obtain ⟨deg,sz⟩ := full h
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
    exact (transfer deg sz (six v).1 (six v).2 (testsQ h).1 (repeated v)
      (testsQ h).2 root rel).2
  exact (nv r).elim
#print axioms selected
end
end HilbertLocal
