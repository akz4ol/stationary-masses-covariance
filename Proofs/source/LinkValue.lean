import Family
import Values
import Quotient
open Matrix Polynomial PhyLean PhyLean.Reversible
namespace GenericSeven
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem link (D : Reversible 3) {q : ℝ} {f : Fin 3 → ℝ}
    (hn : q ≠ 0) (hf : D.critical q f) {s t : ℝ} (ht : t ≠ 0)
    (hd : D.score f = fun i => t*D.direction 1 s i) :
    eval s (num (inputs D)) = q * eval s (den (inputs D)) := by
  let d := fun i => D.π 2 * D.direction 1 s i
  let u := D.π 0 * D.π 1 * D.π 2
  let v := fun i => cof d i / D.π i
  have pos := (D.positive 2).ne'
  have sc : D.score f = fun i => (t / D.π 2) * d i := by
    funext i
    rw [hd]
    dsimp only [d]
    field_simp
  have eq := D.critical_quotient hn hf (div_ne_zero ht pos) sc
  have m : D.second d * D.moment (u • v) = q * (u^2 * delta3 d ^ 2) := by
    have hm : D.moment (u • v) = u^2 * D.moment v := by
      rw [moment,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,moment]
      ring
    change D.second d * D.moment v = q * delta3 d ^ 2 at eq
    rw [hm]
    linear_combination u^2 * eq
  have h0 : (u • v) 0 = (d 1^2 - d 2^2)*(D.π 1*D.π 2) := by
    change u * ((d 1^2-d 2^2)/D.π 0) = _
    have := D.positive 0
    unfold u
    field_simp
  have h1 : (u • v) 1 = (d 2^2 - d 0^2)*(D.π 0*D.π 2) := by
    change u * ((d 2^2-d 0^2)/D.π 1) = _
    have := D.positive 1
    unfold u
    field_simp
  have h2 : (u • v) 2 = (d 0^2 - d 1^2)*(D.π 0*D.π 1) := by
    change u * ((d 0^2-d 1^2)/D.π 2) = _
    unfold u
    field_simp
  have ht' := D.total
  have r0 := D.row 0
  have r1 := D.row 1
  have r2 := D.row 2
  simp [Fin.sum_univ_succ] at ht' r0 r1 r2
  have e : D.H 1 0 = D.H 0 1 := D.balance 1 0
  have e' : D.H 2 0 = D.H 0 2 := D.balance 2 0
  have e'' : D.H 2 1 = D.H 1 2 := D.balance 2 1
  have a : 1-D.π 0-D.π 1 = D.π 2 := by linarith
  have b : D.π 0-D.H 0 1-D.H 0 2 = D.H 0 0 := by linarith
  have c : D.π 1-D.H 0 1-D.H 1 2 = D.H 1 1 := by linarith
  have j : D.π 2-D.H 0 2-D.H 1 2 = D.H 2 2 := by linarith
  have p : d 0 = D.π 2 := mul_one _
  have y : d 1 = D.π 2*s := rfl
  have z : d 2 = -(D.π 0 + D.π 1*s) := by
    change D.π 2 * (-(D.π 0 * 1 + D.π 1*s) / D.π 2) = _
    rw [mul_one]
    exact mul_div_cancel₀ _ pos
  have tri (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by simp [Fin.sum_univ_succ]
  simp only [num,den,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_C,eval_neg,
    show inputs D 0 = D.π 0 from rfl,show inputs D 1 = D.π 1 from rfl,
    show inputs D 2 = D.H 0 1 from rfl,show inputs D 3 = D.H 0 2 from rfl,
    show inputs D 4 = D.H 1 2 from rfl,a,b,c,j]
  simp only [second,mean,moment,delta3,mulVec,dotProduct,tri,h0,h1,h2,e,e',e'',
    show cof d 0 = d 1^2-d 2^2 from rfl,show cof d 1 = d 2^2-d 0^2 from rfl,
    show cof d 2 = d 0^2-d 1^2 from rfl,p,y,z] at m
  exact m
end
end GenericSeven
