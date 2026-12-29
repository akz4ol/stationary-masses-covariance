import Interior
open Matrix Finset
namespace PhyLean.Reversible
noncomputable section
variable (C : Reversible 3)
set_option maxHeartbeats 1500000

def cof (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![d 1^2-d 2^2,d 2^2-d 0^2,d 0^2-d 1^2]

def delta3 (d : Fin 3 → ℝ) := d ⬝ᵥ cof d

def numerator3 (d : Fin 3 → ℝ) :=
  C.second d * C.moment (fun i => cof d i / C.π i)

private theorem tri (f : Fin 3 → ℝ) : ∑ i, f i = f 0+f 1+f 2 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem cofactor_system (d w : Fin 3 → ℝ)
    (a : ∑ i, w i = 0) (b : ∑ i, w i*d i = 1) (c : ∑ i, w i*d i^2 = 0) :
    ∀ i, delta3 d*w i = cof d i := by
  simp only [tri] at a b c
  intro i
  unfold delta3
  rw [dotProduct,tri]
  fin_cases i
  · change (d 0*cof d 0+d 1*cof d 1+d 2*cof d 2)*w 0 = d 1^2-d 2^2
    rw [show cof d 0 = d 1^2-d 2^2 from rfl,show cof d 1 = d 2^2-d 0^2 from rfl,
      show cof d 2 = d 0^2-d 1^2 from rfl]
    linear_combination (d 1*d 2^2-d 2*d 1^2)*a+(d 1^2-d 2^2)*b+(d 2-d 1)*c
  · change (d 0*cof d 0+d 1*cof d 1+d 2*cof d 2)*w 1 = d 2^2-d 0^2
    rw [show cof d 0 = d 1^2-d 2^2 from rfl,show cof d 1 = d 2^2-d 0^2 from rfl,
      show cof d 2 = d 0^2-d 1^2 from rfl]
    linear_combination (d 2*d 0^2-d 0*d 2^2)*a+(d 2^2-d 0^2)*b+(d 0-d 2)*c
  · change (d 0*cof d 0+d 1*cof d 1+d 2*cof d 2)*w 2 = d 0^2-d 1^2
    rw [show cof d 0 = d 1^2-d 2^2 from rfl,show cof d 1 = d 2^2-d 0^2 from rfl,
      show cof d 2 = d 0^2-d 1^2 from rfl]
    linear_combination (d 0*d 1^2-d 1*d 0^2)*a+(d 0^2-d 1^2)*b+(d 1-d 0)*c

theorem critical_quotient {q : ℝ} {f d : Fin 3 → ℝ} {t : ℝ}
    (hn : q ≠ 0) (hf : C.critical q f) (ht : t ≠ 0)
    (hd : C.score f = fun i => t*d i) :
    C.numerator3 d = q * delta3 d ^ 2 := by
  let x := fun i => f i-C.mean f
  let g := C.score f
  have mx : C.mean x = 0 := by
    simp only [mean,x,mul_sub,sum_sub_distrib,← Finset.sum_mul,C.total,one_mul,sub_self]
  obtain ⟨mg,sg⟩ := C.score_moments hn hf
  have p := C.score_relations hf.1 hf.2.1
  obtain ⟨j,_,_⟩ := C.three_identities x g (C.mean f) mx mg sg
    (fun i => (p i).1) (fun i => (p i).2)
  have cross : C.mean (fun i => x i*g i) = 1 := by
    have e (i) : x i*g i = C.mean f*x i-C.mean f*g i+1 := by
      have h : (C.mean f-g i)*x i = C.mean f*g i-1 := (p i).2
      linarith only [h]
    change C.mean g = 0 at mg
    simp only [mean] at mx mg ⊢
    simp only [e,mul_add,mul_sub,mul_one,mul_left_comm (C.π _) (C.mean f),
      sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,mx,mg,C.total,mul_zero,sub_zero,zero_add]
  let w := fun i => t*(C.π i*x i)
  have a : ∑ i, w i = 0 := by rw [show (∑ i, w i) = t*C.mean x from (mul_sum ..).symm,mx,mul_zero]
  have b : ∑ i, w i*d i = 1 := by
    rw [← cross,mean]
    apply sum_congr rfl
    intro i _
    unfold w g
    rw [hd]; ring
  have c : ∑ i, w i*d i^2 = 0 := by
    apply mul_left_cancel₀ ht
    rw [mul_zero,← j,mean,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold w g
    rw [hd]; ring
  have h := cofactor_system d w a b c
  have e : (fun i => cof d i / C.π i) = fun i => (delta3 d*t)*x i := by
    funext i
    rw [← h,div_eq_iff (C.positive i).ne']
    unfold w; ring
  have v : t^2*C.second d = 1 := by
    rw [hd] at sg
    simpa only [second,mean,mul_pow,mul_left_comm (C.π _) (t^2),← Finset.mul_sum] using sg
  have m : C.moment x = q := (C.centered_moment f).trans hf.2.2.1
  have scale (r : ℝ) : C.moment (fun i => r*x i) = r^2*C.moment x := by
    change (r • x) ⬝ᵥ (C.H *ᵥ (r • x)) = _
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,moment]
    ring
  rw [numerator3,e,scale,m]
  linear_combination q*delta3 d^2*v
#print axioms critical_quotient
end
end PhyLean.Reversible
