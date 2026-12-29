import PhyLean.NegativeSharp
import PhyLean.NegativeUniversal

/-! Values below minus one force an interior scale, hence actual attainment. -/
open Matrix Finset
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n)

theorem moment_floor (x : Fin n → ℝ) :
    -C.mean (fun i => x i^2) ≤ C.moment x := by
  let u := fun i => x i^2
  let v := fun i => -(x i^2)
  have h : C.mean v = -C.mean u := by simp [mean,v,u]
  have l : -2*C.moment x ≤ ∑ i, ∑ j, C.H i j*(u i-v j) := by
    unfold moment
    simp only [dotProduct,mulVec,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have hw : 0 ≤ C.H i j := mul_nonneg (C.positive i).le (C.nonneg i j)
    unfold u v
    linarith only [mul_nonneg hw (sq_nonneg (x i+x j))]
  rw [C.pair_sum,h] at l
  change -C.mean u ≤ _
  linarith only [l]

theorem interior {x r : Fin n → ℝ} {t : ℝ} (hz : (x,t,r) ∈ C.feasible)
    (low : C.moment x < -1) : 0 < t ∧ t < 1 := by
  change C.mean x = 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧ C.mean r = 1 ∧
    ∀ i, 0 ≤ r i ∧ 0 ≤ 1+t*x i ∧ (x i+t)^2 ≤ (1+t*x i)*r i at hz
  obtain ⟨hm,ht,hu,hr,h⟩ := hz
  constructor
  · by_contra! b
    have e := ht.antisymm b
    have u : C.mean (fun i => x i^2) ≤ C.mean r := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (by simpa [← e] using (h i).2.2) (C.positive i).le
    linarith only [C.moment_floor x,low,u,hr]
  · by_contra! b
    have e := hu.antisymm b
    have p (i : Fin n) : 0 ≤ x i+1 := by simpa [e,add_comm] using (h i).2.1
    have a : 0 ≤ C.moment (fun i => x i+1) := by
      unfold moment dotProduct
      apply sum_nonneg
      intro i _
      apply mul_nonneg (p i)
      exact sum_nonneg (s := univ) fun j _ =>
        mul_nonneg (mul_nonneg (C.positive i).le (C.nonneg i j)) (p j)
    rw [C.shift,hm] at a
    linarith

theorem interior_witness {x r : Fin n → ℝ} {t : ℝ} (hz : (x,t,r) ∈ C.feasible)
    (he : C.moment x = C.negativePart) (ht : 0 < t) (hu : t < 1)
    (low : C.negativePart < 0) :
    ∃ f, (∀ i, 0 < f i) ∧ C.loss f = 1 ∧ C.cov f = C.negativePart := by
  obtain ⟨hm,_,_,hr,h⟩ := hz
  let a := 1/t
  have ha : 0 < a := one_div_pos.mpr ht
  have at1 : a*t = 1 := div_mul_cancel₀ _ ht.ne'
  let f := fun i => x i + a
  have hf (i : Fin n) : 0 < f i := by
    have l : 0 < 1+t*x i := by
      refine lt_of_le_of_ne (h i).2.1 ?_
      intro e
      have q : (x i+t)^2 ≤ (1+t*x i)*r i := (h i).2.2
      rw [← e,zero_mul] at q
      have z := sq_eq_zero_iff.mp (q.antisymm (sq_nonneg _))
      nlinarith [congrArg (fun v : ℝ => t*v) z]
    exact pos_of_mul_pos_left (by unfold f; linarith : 0 < f i*t) ht.le
  have mf : C.mean f = a := by unfold f; rw [C.mean_shift,hm,zero_add]
  have cf : C.cov f = C.negativePart := by
    unfold f
    rw [C.cov_shift,cov,hm,he]; ring
  have l : C.loss f ≤ 1 := by
    refine (C.loss_trial hf (a-t)).trans ?_
    rw [mf,Finset.mul_sum]
    refine le_trans (b := C.mean r) ?_ (le_of_eq hr)
    apply sum_le_sum
    intro i _
    have hi := hf i
    have b : a*(x i+t)^2 ≤ f i*r i := by
      refine (mul_le_mul_of_nonneg_left (h i).2.2 ha.le).trans_eq ?_
      rw [← mul_assoc,mul_add,← mul_assoc,at1,mul_one,one_mul,add_comm]
    rw [show f i-(a-t) = x i+t by unfold f; ring]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left b (C.positive i).le]
  refine ⟨f,hf,l.antisymm ?_,cf⟩
  have b := C.minimum_valid f hf
  rw [cf] at b
  by_contra! bad
  linarith only [b,mul_neg_of_neg_of_pos (by linarith : C.negativePart < 0) (sub_pos.mpr bad)]

theorem attained_below (low : C.negativePart < -1) :
    ∃ f, (∀ i, 0 < f i) ∧ C.loss f = 1 ∧ C.cov f = C.negativePart := by
  obtain ⟨⟨x,t,r⟩,hz,he⟩ := C.minimum.1
  change C.moment x = C.negativePart at he
  obtain ⟨ht,hu⟩ := C.interior hz (he.trans_lt low)
  exact C.interior_witness hz he ht hu (by linarith)

theorem strict_floor : -2 < C.negativePart := by
  by_cases h : C.negativePart < -1
  · obtain ⟨f,hf,e,g⟩ := C.attained_below h
    have l := C.universal_remainder hf
    rw [e,g] at l
    have ne : C.mean f-C.harmonic f ≠ 0 := by
      intro a
      rw [loss,a,mul_zero] at e
      norm_num at e
    linarith only [l,sq_pos_of_ne_zero ne]
  · linarith

end
end PhyLean.Reversible
