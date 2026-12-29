import ProjectField
import Mathlib.RingTheory.PowerBasis
open Polynomial Sectional IntermediateField Module Finset
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2000000
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem primePowers (x : L) (d : finrank K L = 7)
    (n : x ∉ (⊥ : IntermediateField K L)) :
    LinearIndependent K (fun i : Fin 7 => x^i.val) := by
  have j := finrank_dvd_of_le_right (show K⟮x⟯ ≤ (⊤ : IntermediateField K L) from le_top)
  rw [finrank_top',d] at j
  have r : finrank K K⟮x⟯ = 7 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp j with h|h
    · exact (n ((IntermediateField.finrank_eq_one_iff.mp h) ▸ mem_adjoin_simple_self K x)).elim
    exact h
  let _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have e := (IntermediateField.adjoin.finrank (IsIntegral.of_finite K x)).symm.trans r
  have t := linearIndependent_pow (K := K) x
  rw [e] at t
  exact t

theorem powers {x : L} (t : Transcendental K x) (w : Fin 45 → K)
    (h : (∑ i, algebraMap K L (w i)*x^i.val) = 0) (j : Fin 45) : w j = 0 := by
  have z : (∑ i, C (w i)*X^i.val : K[X]) = 0 := by
    apply transcendental_iff_injective.mp t
    simpa only [map_sum,map_mul,aeval_C,map_pow,aeval_X,map_zero] using h
  have e := congrArg (fun p : K[X] => p.coeff j.val) z
  simp [finsetSum_coeff,Fin.val_inj] at e
  exact e

theorem jointPowers {x y : L} (t : Transcendental K x) (d : finrank K⟮x⟯ L = 7)
    (n : y ∉ K⟮x⟯) (w : BasisIdx → K)
    (e : ∑ i, algebraMap K L (w i)*x^i.1.val*y^i.2.val = 0) : w = 0 := by
  let E := K⟮x⟯
  have r : y ∉ (⊥ : IntermediateField E L) := by
    intro h
    obtain ⟨u,rfl⟩ := IntermediateField.mem_bot.mp h
    exact n u.property
  let u : E := ⟨x,mem_adjoin_simple_self K x⟩
  let f := fun j : Fin 7 => ∑ i : Fin 45, algebraMap K E (w (i,j))*u^i.val
  have z : (∑ j, f j • y^j.val) = 0 := by
    rw [Fintype.sum_prod_type,sum_comm] at e
    simp only [f,Algebra.smul_def,map_sum,map_mul,map_pow,sum_mul]
    exact e
  have h := Fintype.linearIndependent_iff.mp (primePowers y d r) f z
  funext i
  apply powers t (fun j => w (j,i.2)) _ i.1
  have l := congrArg (algebraMap E L) (h i.2)
  simp only [f,map_sum,map_mul,map_pow,map_zero] at l
  exact l
#print axioms jointPowers
end
end TraceSeven.Projective
