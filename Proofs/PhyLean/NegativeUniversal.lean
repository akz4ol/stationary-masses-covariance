import PhyLean.Reversible

/-! A dimension-independent lower bound from three-term arithmetic-geometric mean. -/
open Finset Matrix
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n) {f : Fin n → ℝ}

private theorem pair {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    3*h^2 - h^3/x - h^3/y ≤ x*y := by
  let z := Real.sqrt (x*y)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have e : z^2 = x*y := Real.sq_sqrt (mul_pos hx hy).le
  have l : 2*z ≤ x+y := by nlinarith [sq_nonneg (x-y)]
  have a := mul_nonneg (mul_nonneg hz (sq_nonneg (z-h)))
    (show 0 ≤ z+2*h by linarith)
  have b := mul_le_mul_of_nonneg_left l (pow_nonneg hh.le 3)
  have c : z^4 = (x*y)^2 := by rw [show z^4 = (z^2)^2 by ring,e]
  field_simp
  linarith only [a,b,c,congrArg (fun t : ℝ => 3*h^2*t) e]

theorem pair_sum (a b : Fin n → ℝ) :
    (∑ i, ∑ j, C.H i j * (a i - b j)) = C.mean a - C.mean b := by
  simp_rw [mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => C.H i j * b j)]
  simp_rw [← Finset.sum_mul,C.row,show ∀ j, (∑ i, C.H i j) = C.π j from C.stationary]
  rfl

theorem product_lower (hf : ∀ i, 0 < f i) : C.harmonic f^2 ≤ C.moment f := by
  let h := C.harmonic f
  have hh : 0 < h := one_div_pos.mpr (C.reciprocal_pos hf)
  let b := fun i => h^3/f i
  let a := fun i => 3*h^2 - b i
  have hb : C.mean b = h^2 := by
    have eq : C.mean b = h^3 * C.reciprocal f := by
      unfold mean b reciprocal
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [eq]
    have e : h*C.reciprocal f = 1 := div_mul_cancel₀ _ (C.reciprocal_pos hf).ne'
    linear_combination h^2 * e
  have ha : C.mean a = 3*h^2 - C.mean b := by
    unfold mean a
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← Finset.sum_mul,C.total,one_mul]
  calc
    _ = ∑ i, ∑ j, C.H i j * (a i - b j) := by
      rw [C.pair_sum,ha,hb]
      change h^2 = _
      ring
    _ ≤ _ := by
      unfold moment dotProduct
      apply sum_le_sum
      intro i _
      rw [mulVec, dotProduct, Finset.mul_sum]
      apply sum_le_sum
      intro j _
      have hw : 0 ≤ C.H i j := mul_nonneg (C.positive i).le (C.nonneg i j)
      exact (mul_le_mul_of_nonneg_left (pair (hf i) (hf j) hh) hw).trans_eq (by ring)

theorem universal_remainder (hf : ∀ i, 0 < f i) :
    (C.mean f-C.harmonic f)^2 ≤ C.cov f + 2*C.loss f := by
  unfold cov loss
  linarith only [C.product_lower hf]

theorem universal : C.Valid (-2) := by
  intro f hf
  linarith only [C.universal_remainder hf,sq_nonneg (C.mean f-C.harmonic f)]

end
end PhyLean.Reversible
