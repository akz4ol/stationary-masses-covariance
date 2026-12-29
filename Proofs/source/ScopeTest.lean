import OpenRegion
import PhyLean.Swap
open PhyLean PhyLean.Reversible PositiveRegion Matrix
namespace AuditScope
noncomputable section
set_option maxHeartbeats 3500000

def u : U := ![1/4,1/4,397/1600,1/800,1/800]
theorem inside : u ∈ region := by
  have a : u 0 = 1/4 := rfl
  have b : u 1 = 1/4 := rfl
  have l : u 2 = 397/1600 := rfl
  have m : u 3 = 1/800 := rfl
  have n : u 4 = 1/800 := rfl
  unfold region
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [mass,a,b,cons_val_two]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [law,a,b,l,m,n,cons_val_two]
  · norm_num [avg,invAvg,mom,law,mass,test,dotProduct,mulVec,Fin.sum_univ_succ,a,b,l,m,n,cons_val_two]

def D := realize u inside
def S := swap (1/4) (by norm_num) (by norm_num)
theorem scaling (f : Fin 3 → ℝ) : D.loss f = S.loss f ∧ D.cov f = 99/100*S.cov f := by
  have a : u 0 = 1/4 := rfl
  have b : u 1 = 1/4 := rfl
  have l : u 2 = 397/1600 := rfl
  have m : u 3 = 1/800 := rfl
  have n : u 4 = 1/800 := rfl
  have eq : D.π = S.π := by
    funext i
    change mass u i = S.π i
    fin_cases i <;> norm_num [mass,a,b,S,swap,cons_val_two]
  constructor
  · simp only [loss,harmonic,reciprocal,mean,eq]
  rw [cov,cov,moment,moment,mean,mean,eq,show D.H = law u from joint _ _]
  norm_num [law,a,b,l,m,n,S,swap,H,dotProduct,mulVec,Fin.sum_univ_succ,cons_val_two]
  ring

theorem rationalOptimum : IsGreatest {q | D.Valid q} (-33/32) := by
  have b : (2:ℝ) = swapRoot (1/4) := swap_radical (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have z := swap_formula (p := 1/4) (by norm_num) (by norm_num)
  rw [← b,show swapValue (1/4) 2 = -25/24 by norm_num [swapValue,swapD,swapM]] at z
  change IsGreatest {q | S.Valid q} (-25/24) at z
  constructor
  · intro f hf
    rw [(scaling f).1,(scaling f).2]
    linarith [z.1 f hf]
  intro q h
  have t : S.Valid (100/99*q) := by
    intro f hf
    have v : q*D.loss f ≤ D.cov f := h f hf
    rw [(scaling f).1,(scaling f).2] at v
    linarith
  linarith [show 100/99*q ≤ -25/24 from z.2 t]

#print axioms rationalOptimum
end
end AuditScope
