import PhyLean.NegativeProgram

/-! Exact reduction, including closure at constant observables and on zero faces. -/
open Finset Matrix
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n) {f : Fin n → ℝ} {c : ℝ}

theorem loss_lift (hf : ∀ i, 0 < f i) (hl : 0 < C.loss f) :
    ∃ z ∈ C.feasible, C.cost z * C.loss f = C.cov f := by
  let m := C.mean f
  let h := C.harmonic f
  let s := Real.sqrt (C.loss f)
  let x := fun i => (f i - m)/s
  let t := s/m
  let r := fun i => (m/s^2)*((f i-h)^2/f i)
  have hm : 0 < m := C.mean_pos hf
  have hh : 0 < h := one_div_pos.mpr (C.reciprocal_pos hf)
  have hs : 0 < s := Real.sqrt_pos_of_pos hl
  have sqs : s^2 = m*(m-h) := Real.sq_sqrt hl.le
  have ex : C.mean x = 0 := by
    unfold x mean
    simp_rw [← mul_div_assoc,mul_sub]
    rw [← Finset.sum_div,sum_sub_distrib,← Finset.sum_mul,C.total,one_mul]
    change (m-m)/s = 0
    simp
  have er : C.mean r = 1 := by
    calc
      _ = (m/s^2) * ∑ i, C.π i / f i * (f i-h)^2 := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        unfold r
        ring
      _ = 1 := by
        rw [show (∑ i, C.π i / f i * (f i-h)^2) = m-h from (C.harmonic_identity hf).symm]
        field_simp
        linarith
  refine ⟨(x,t,r),⟨ex,(div_pos hs hm).le,(div_le_one hm).mpr ?_,er,?_⟩,?_⟩
  · nlinarith [mul_pos hm hh]
  · intro i
    have hi := hf i
    have a : 1+t*x i = f i/m := by unfold t x; field_simp; ring
    have b : x i+t = (f i-h)/s := by unfold t x; field_simp; linarith
    change 0 ≤ r i ∧ 0 ≤ 1+t*x i ∧ (x i+t)^2 ≤ (1+t*x i)*r i
    rw [a,b]
    refine ⟨by unfold r; positivity,(div_pos hi hm).le,le_of_eq ?_⟩
    unfold r
    field_simp
  · have e : x = s⁻¹ • (fun i => f i-C.mean f) := by
      funext i
      simp [x,m,div_eq_mul_inv,mul_comm]
    change C.moment x * C.loss f = C.cov f
    have sl : C.loss f = s^2 := sqs.symm
    rw [e,moment,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← moment,C.centered_moment,sl]
    field_simp

theorem minimum_valid : C.Valid C.negativePart := by
  intro f hf
  rcases (C.loss_nonneg hf).eq_or_lt with e|e
  · have h := C.constant_of_loss hf e.symm
    have m : C.mean f = C.harmonic f := by
      unfold mean
      conv_lhs => arg 2; ext i; rw [h i]
      rw [← Finset.sum_mul,C.total,one_mul]
    rw [← e,mul_zero,C.covariance]
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    rw [h i,m,sub_self,mul_zero,zero_mul]
  obtain ⟨z,hz,eq⟩ := C.loss_lift hf e
  exact (mul_le_mul_of_nonneg_right (C.minimum.2 (Set.mem_image_of_mem C.cost hz)) e.le).trans_eq eq

theorem loss_trial (hf : ∀ i, 0 < f i) (b : ℝ) :
    C.loss f ≤ C.mean f * ∑ i, C.π i/f i * (f i-b)^2 := by
  apply mul_le_mul_of_nonneg_left _ (C.mean_pos hf).le
  have e (i : Fin n) : C.π i / f i * (f i-b)^2 =
      C.π i*f i - C.π i*(2*b) + C.π i/f i*b^2 := by
    have hi := hf i
    field_simp
    ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,C.total]
  change C.mean f - 1/C.reciprocal f ≤ C.mean f - 1*(2*b) + C.reciprocal f*b^2
  apply le_of_mul_le_mul_left _ (C.reciprocal_pos hf)
  rw [mul_sub, mul_one_div_cancel (C.reciprocal_pos hf).ne']
  nlinarith only [sq_nonneg (C.reciprocal f*b-1)]

private theorem choose_shift {x : Fin n → ℝ} {t δ : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i, 0 ≤ 1+t*x i) (hd : 0 < δ) (hn : 0 < n) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, 0 < x i+a ∧ a*(1+t*x i) ≤ (1+δ)*(x i+a) := by
  rcases ht.eq_or_lt with e|e
  · subst t
    obtain ⟨i,_,h⟩ := exists_min_image univ x ⟨⟨0,hn⟩,mem_univ _⟩
    let a := (1+δ)*(|x i|+1)/δ
    have ha : 0 < a := by unfold a; positivity
    have eq : a*δ = (1+δ)*(|x i|+1) := div_mul_cancel₀ _ hd.ne'
    refine ⟨a,ha,fun j => ?_⟩
    have l : 0 < |x i|+1+x j := by linarith [neg_le_abs (x i),h j (mem_univ _)]
    have z := mul_pos (show 0 < 1+δ by linarith) l
    have w : 0 < δ*(x j+a) := by linarith [abs_nonneg (x i),mul_pos hd l]
    exact ⟨pos_of_mul_pos_right w hd.le,by linarith⟩
  · let a := (1+δ)/t
    have ha : 0 < a := by unfold a; positivity
    have eq : a*t = 1+δ := div_mul_cancel₀ _ e.ne'
    refine ⟨a,ha,fun j => ?_⟩
    have h : 0 < (x j+a)*t := by linarith [hx j]
    have q := congrArg (fun z : ℝ => z*x j) eq
    exact ⟨pos_of_mul_pos_left h e.le,by linarith [mul_pos ha hd]⟩

/-- A single argument covers both t=0 and observables approaching a zero face. -/
theorem approximate {z : Point n} (hz : z ∈ C.feasible) {δ : ℝ} (hd : 0 < δ) :
    ∃ f, (∀ i, 0 < f i) ∧ C.cov f = C.cost z ∧ C.loss f ≤ 1+δ := by
  rcases z with ⟨x,t,r⟩
  obtain ⟨hm,ht,_,hr,h⟩ := hz
  obtain ⟨a,ha,q⟩ := choose_shift (x := x) ht (fun i => (h i).2.1) hd C.size
  let f (i : Fin n) := x i+a
  have hf (i : Fin n) : 0 < f i := (q i).1
  refine ⟨f,hf,?_,(C.loss_trial hf (a-t)).trans ?_⟩
  · change C.cov (fun i => x i+a) = C.moment x
    rw [C.cov_shift,cov,hm]; ring
  have e : C.mean f = a := by unfold f; rw [C.mean_shift,hm,zero_add]
  rw [e,Finset.mul_sum]
  calc
    _ ≤ ∑ i, (1+δ)*(C.π i*r i) := by
      apply sum_le_sum
      intro i _
      have hi := hf i
      have l : a*(x i+t)^2 ≤ (1+δ)*f i*r i := by
        refine (mul_le_mul_of_nonneg_left (h i).2.2 ha.le).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (q i).2 (h i).1
      rw [show f i-(a-t) = x i+t by unfold f; ring]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left l (C.positive i).le]
    _ = _ := by rw [← Finset.mul_sum,show (∑ i, C.π i*r i) = 1 from hr,mul_one]

theorem program_maximal (hc : c ≤ 0) (v : C.Valid c) : c ≤ C.negativePart := by
  by_contra! bad
  let δ := (c-C.negativePart)/(1-c)
  have den : 0 < 1-c := by linarith
  have hd : 0 < δ := div_pos (sub_pos.mpr bad) den
  have eq : δ*(1-c) = c-C.negativePart := div_mul_cancel₀ _ den.ne'
  obtain ⟨f,hf,e,l⟩ := C.approximate C.minimizer.choose_spec.1 hd
  change C.cov f = C.negativePart at e
  linarith only [eq,hd,e,v f hf,mul_le_mul_of_nonpos_left l hc]

theorem negative_sharp (h : ¬ C.H.PosSemidef) :
    C.negativePart < 0 ∧ IsGreatest {c | C.Valid c} C.negativePart := by
  have neg {k : ℝ} (v : C.Valid k) : k < 0 := lt_of_not_ge fun e => C.no_nonnegative h e v
  exact ⟨neg C.minimum_valid,C.minimum_valid,fun _ v => C.program_maximal (neg v).le v⟩

end
end PhyLean.Reversible
