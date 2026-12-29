import RationalChart
open Matrix Finset IntermediateField
namespace PhyLean.Reversible
noncomputable section
variable (C : Reversible 3)
set_option maxHeartbeats 1500000

private theorem cov_mem (r : C.RationalJoint) (K : IntermediateField ℚ ℝ)
    {y : Fin 3 → ℝ} (v : ∀ i, y i ∈ K) : C.cov y ∈ K := by
  have b : BaseQ ≤ K := bot_le
  have h : C.mean y ∈ K := by
    unfold mean
    exact sum_mem fun i _ => mul_mem (b (C.rat_mass r i)) (v i)
  apply sub_mem _ (pow_mem h 2)
  unfold moment dotProduct
  refine sum_mem fun i _ => mul_mem (v i) ?_
  change (∑ j, C.H i j*y j) ∈ K
  exact sum_mem fun j _ => mul_mem (b (r i j)) (v j)

/-- The score normalization can involve a square root. Its square, the scaled
recovery mean, and the scaled reconstructed observable stay in the slope field. -/
theorem recover_cov_mem (r : C.RationalJoint) (K : IntermediateField ℚ ℝ)
    {g d : Fin 3 → ℝ} {t : ℝ} (v : ∀ i, d i ∈ K)
    (hd : g = fun i => t*d i) (ht : t ≠ 0) (sg : C.second g = 1)
    (jg : C.third g ≠ 0) (lt : ∀ i, g i < C.recoveryMean g) :
    C.cov (C.recover g) ∈ K := by
  have b : BaseQ ≤ K := bot_le
  have mv : C.second d ∈ K := by
    unfold second mean
    exact sum_mem fun i _ => mul_mem (b (C.rat_mass r i)) (pow_mem (v i) 2)
  have mj : C.third d ∈ K := by
    unfold third mean
    exact sum_mem fun i _ => mul_mem (b (C.rat_mass r i)) (pow_mem (v i) 3)
  have mt : pairTerms d ∈ K := add_mem (add_mem (mul_mem (v 0) (v 1))
    (mul_mem (v 0) (v 2))) (mul_mem (v 1) (v 2))
  have a : t^2*C.second d = 1 := by
    rw [hd] at sg
    simpa only [second,mean,mul_pow,mul_left_comm (C.π _) (t^2),← Finset.mul_sum] using sg
  have j : C.third g = t^3*C.third d := by
    rw [hd]
    simp only [third,mean,mul_pow,mul_left_comm (C.π _) (t^3),← Finset.mul_sum]
  have k : pairTerms g = t^2*pairTerms d := by rw [hd]; unfold pairTerms; ring
  have nj : C.third d ≠ 0 := by intro h; apply jg; rw [j,h,mul_zero]
  have ts : t^2 ∈ K := by
    rw [eq_inv_of_mul_eq_one_left a]
    exact inv_mem mv
  have m : t*C.recoveryMean g = (C.second d+pairTerms d)/C.third d := by
    rw [recoveryMean,k,j]
    field_simp
    linarith only [a]
  have mm : t*C.recoveryMean g ∈ K := by rw [m]; exact div_mem (add_mem mv mt) mj
  let y := C.recover g
  have scaled (i) : t*y i ∈ K := by
    have w : C.recoveryMean g - g i ≠ 0 := (sub_pos.mpr (lt i)).ne'
    have e : t*y i = ((t*C.recoveryMean g)^2-t^2) /
        (t*C.recoveryMean g-t^2*d i) := by
      have p : g i = t*d i := congrFun hd i
      have z : t*C.recoveryMean g-t^2*d i = t*(C.recoveryMean g-g i) := by rw [p]; ring
      rw [z,eq_div_iff (mul_ne_zero ht w)]
      unfold y recover
      field_simp
    rw [e]
    exact div_mem (sub_mem (pow_mem mm 2) ts) (sub_mem mm (mul_mem ts (v i)))
  have sm : C.mean (fun i => t*y i) = t*C.mean y := by
    simp only [mean,mul_left_comm (C.π _) t,← Finset.mul_sum]
  have sq : C.moment (fun i => t*y i) = t^2*C.moment y := by
    change (t • y) ⬝ᵥ (C.H *ᵥ (t • y)) = _
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,moment]
    ring
  have e : C.cov y = C.cov (fun i => t*y i)*C.second d := by
    rw [cov,cov,sq,sm]
    linear_combination (C.mean y^2-C.moment y)*a
  change C.cov y ∈ K
  rw [e]
  exact mul_mem (C.cov_mem r K scaled) mv

theorem interior_bound (r : C.RationalJoint) (h : ¬ C.H.PosSemidef)
    {g : Fin 3 → ℝ} (z : C.septic g = 0) (mg : C.mean g = 0) (sg : C.second g = 1)
    (jg : C.third g ≠ 0) (lt : ∀ i, g i < C.recoveryMean g) :
    DegreeAtMost 7 (C.cov (C.recover g)) := by
  obtain ⟨a,s,t,l,u,k,e⟩ := C.projective_cover mg sg z
  have y : DegreeAtMost 7 s := by
    rcases l with rfl|⟨_,rfl⟩
    · exact C.slope_bound r h e
    exact (bound_of_rat (one_mem BaseQ)).mono (by decide)
  apply y.in_simple
  let K := ℚ⟮s⟯
  have m (i) : C.π i ∈ K := (show BaseQ ≤ K from bot_le) (C.rat_mass r i)
  have x : a ∈ K := by
    rcases l with rfl|⟨rfl,_⟩
    · exact one_mem _
    exact zero_mem _
  have ms : s ∈ K := mem_adjoin_simple_self _ _
  have v (i) : C.direction a s i ∈ K := by
    fin_cases i
    · exact x
    · exact ms
    exact div_mem (neg_mem (add_mem (mul_mem (m 0) x) (mul_mem (m 1) ms))) (m 2)
  exact C.recover_cov_mem r K v k u sg jg lt

end
end PhyLean.Reversible
