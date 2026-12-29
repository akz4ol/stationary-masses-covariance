import Certified
open Matrix Finset
namespace PhyLean.Reversible
noncomputable section
variable (C : Reversible 3)

/-- Rational reconstruction, normalized to harmonic mean one. -/
def scoreProfile (d : Fin 3 → ℝ) (i : Fin 3) :=
  let A := C.second d*(C.second d+pairTerms d)
  A/(A-C.third d*d i)

theorem scoreProfile_of_critical {f d : Fin 3 → ℝ} {z t : ℝ} (hz : z < -1)
    (hf : C.critical z f) (ht : t ≠ 0) (hd : C.score f = fun i => t*d i) :
    ∀ i, f i = C.harmonic f*C.scoreProfile d i := by
  let x := fun i => f i-C.mean f
  let g := C.score f
  have mx : C.mean x = 0 := by
    simp only [mean,x,mul_sub,sum_sub_distrib,← Finset.sum_mul,C.total,one_mul,sub_self]
  obtain ⟨mg,sg⟩ := C.score_moments (by linarith : z ≠ 0) hf
  have p := C.score_relations hf.1 hf.2.1
  obtain ⟨a,b⟩ := C.three_eliminate x g (C.mean f) mx mg sg
    (fun i => (p i).1) (fun i => (p i).2)
  have j : C.third g ≠ 0 := by
    intro h
    have e : C.moment x = z := (C.centered_moment f).trans hf.2.2.1
    have v : C.second x = 1 := by rw [b h]; exact sg
    have w : 0 ≤ ∑ i, ∑ k, C.H i k*(x i+x k)^2 :=
      sum_nonneg fun i _ => sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (C.positive i).le (C.nonneg i k)) (sq_nonneg _)
    have row : ∑ i, ∑ k, C.H i k*x i^2 = C.second x := by
      simp only [← Finset.sum_mul,C.row,second,mean]
    have col : ∑ i, ∑ k, C.H i k*x k^2 = C.second x := by
      rw [sum_comm]
      have u (k) : ∑ i, C.H i k = C.π k := C.stationary k
      simp only [← Finset.sum_mul,u,second,mean]
    have id (i k) : C.H i k*(x i+x k)^2 =
        C.H i k*x i^2+C.H i k*x k^2+2*(x i*(C.H i k*x k)) := by ring
    simp only [id,sum_add_distrib,← Finset.mul_sum,row,col] at w
    have l : 0 ≤ C.second x+C.second x+2*C.moment x := w
    linarith only [l,e,v,hz]
  have v : t^2*C.second d = 1 := by
    rw [hd] at sg
    simpa only [second,mean,mul_pow,mul_left_comm (C.π _) (t^2),← Finset.mul_sum] using sg
  have u : C.third g = t^3*C.third d := by
    unfold g
    rw [hd]
    simp only [third,mean,mul_pow,mul_left_comm (C.π _) (t^3),← Finset.mul_sum]
  have w : pairTerms g = t^2*pairTerms d := by
    unfold g; rw [hd]; unfold pairTerms; ring
  rw [u,w] at a
  let A := C.second d*(C.second d+pairTerms d)
  have e : C.mean f*C.third d = t*A := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    unfold A
    linear_combination a - (1+t^2*(C.second d+pairTerms d))*v
  have nj : C.third d ≠ 0 := by intro z'; apply j; rw [u,z',mul_zero]
  intro i
  have l : C.mean f - t*d i ≠ 0 := (sub_pos.mpr (show t*d i < C.mean f by
    have h := (p i).1; rw [hd] at h; exact h)).ne'
  have den : A-C.third d*d i ≠ 0 := by
    intro eq
    apply mul_ne_zero l nj
    linear_combination e + t*eq
  change f i = C.harmonic f*(A/(A-C.third d*d i))
  rw [← mul_div_assoc,eq_div_iff den]
  have r : t*d i = C.mean f*(1-C.harmonic f/f i) := (congrFun hd i).symm
  have hfi := hf.1 i
  field_simp at r
  apply mul_left_cancel₀ ht
  linear_combination -C.third d*r + (C.harmonic f-f i)*e

theorem scoreProfile_attains {f d : Fin 3 → ℝ} {z t : ℝ} (hz : z < -1)
    (hf : C.critical z f) (ht : t ≠ 0) (hd : C.score f = fun i => t*d i) :
    (∀ i, 0 < C.scoreProfile d i) ∧ C.harmonic (C.scoreProfile d) = 1 ∧
    0 < C.loss (C.scoreProfile d) ∧ C.cov (C.scoreProfile d) = z*C.loss (C.scoreProfile d) := by
  let r := C.harmonic f
  let y := C.scoreProfile d
  have hr : 0 < r := one_div_pos.mpr (C.reciprocal_pos hf.1)
  have e : f = fun i => r*y i := funext (C.scoreProfile_of_critical hz hf ht hd)
  have pos (i) : 0 < y i := by
    have k := hf.1 i; rw [e] at k
    exact pos_of_mul_pos_right k hr.le
  have m : C.mean f = r*C.mean y := by
    rw [e]; simp only [mean,mul_left_comm (C.π _) r,← Finset.mul_sum]
  have h : C.harmonic y = 1 := by
    have a : r*C.reciprocal f = C.reciprocal y := by
      rw [e,reciprocal,reciprocal,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      have k := pos i
      field_simp
    rw [harmonic,← a]
    unfold r harmonic
    have k := C.reciprocal_pos hf.1
    field_simp
  have v : C.moment f = r^2*C.moment y := by
    rw [e]
    change (r • y) ⬝ᵥ (C.H *ᵥ (r • y)) = _
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,moment]
    ring
  have l : r^2*C.loss y = 1 := by
    have hl : C.mean f*(C.mean f-r) = 1 := hf.2.1
    rw [m] at hl
    rw [loss,h]
    linarith only [hl]
  refine ⟨pos,h,pos_of_mul_pos_right (by rw [l]; norm_num) (sq_nonneg r),?_⟩
  change C.cov y = z*C.loss y
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  have c := hf.2.2.1
  rw [cov,m,v] at c
  rw [cov]
  linear_combination c-z*l

namespace InteriorExample
def winner (z : ℝ) := chain.scoreProfile (chain.direction 1 (slope z))

theorem exact_optimizer {z : ℝ} (m : z ∈ Set.Ioo lower upper) (e : valueP z = 0) :
    IsGreatest {c | chain.Valid c} z ∧ (∀ i, 0 < winner z i) ∧
      chain.harmonic (winner z) = 1 ∧ 0 < chain.loss (winner z) ∧
      chain.cov (winner z) = z*chain.loss (winner z) := by
  obtain ⟨k,f,hf,t,ht,d⟩ := sharp_root m e
  exact ⟨k,chain.scoreProfile_attains (m.2.trans (by norm_num [upper])) hf ht d⟩

theorem normalized_rigidity {f : Fin 3 → ℝ} (p : ∀ i, 0 < f i)
    (l : chain.loss f = 1) (w : chain.cov f = chain.negativePart) :
    ∀ i, f i = chain.harmonic f*winner chain.negativePart i := by
  have h := chain.critical_of_equal p l w
  obtain ⟨t,u,k⟩ := (algebraic_critical (chain.negative_sharp indefinite).1.ne h).2
  exact chain.scoreProfile_of_critical interior.1 h u k

#print axioms exact_optimizer
#print axioms normalized_rigidity
end InteriorExample
end
end PhyLean.Reversible
