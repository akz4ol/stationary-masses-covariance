import PhyLean.CovarianceScope

/-! Quadratic optimization for the nonpositive part of the sharp coefficient.
The coordinates of a point are the centered observable, its relative scale
and a vector of nonnegative quadratic bounds. -/
open Finset Matrix
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n)

abbrev Point (n : ℕ) := (Fin n → ℝ) × ℝ × (Fin n → ℝ)

def feasible : Set (Point n) := {z |
  C.mean z.1 = 0 ∧ 0 ≤ z.2.1 ∧ z.2.1 ≤ 1 ∧ C.mean z.2.2 = 1 ∧
  ∀ i, 0 ≤ z.2.2 i ∧ 0 ≤ 1 + z.2.1*z.1 i ∧
    (z.1 i + z.2.1)^2 ≤ (1+z.2.1*z.1 i)*z.2.2 i}

def cost (z : Point n) := C.moment z.1

theorem feasible_zero : ((fun _ => 0),0,(fun _ => 1)) ∈ C.feasible := by
  simp [feasible,mean,C.total]

theorem feasible_closed : IsClosed C.feasible := by
  unfold feasible mean
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ?_
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter ?_
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter ?_
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ?_
  apply isClosed_iInter
  intro i
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter ?_
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

private theorem box {x t r : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hr : 0 ≤ r)
    (h : (x+t)^2 ≤ (1+t*x)*r) : -(r+2) ≤ x ∧ x ≤ r+2 := by
  constructor
  · by_contra! hx
    have e : x+t < -(r+1) := by linarith
    have l := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht (show x ≤ 0 by linarith)) hr
    nlinarith [sq_nonneg (x+t+(r+1)),mul_neg_of_neg_of_pos
      (show x+t+(r+1)<0 by linarith) (show 0<r+1 by linarith)]
  · by_contra! hx
    have hp : 0 < x := by linarith
    have l := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp.le hu) hr
    nlinarith [mul_nonneg ht hp.le,mul_pos hp (show 0 < x-r-2 by linarith)]

theorem feasible_radius {B : ℝ} (hb : ∀ i, 1/C.π i+2 ≤ B) :
    ∀ z ∈ C.feasible, ∀ i, |z.1 i| ≤ B := by
  let b (i : Fin n) := 1/C.π i
  rintro ⟨x,t,r⟩ ⟨_,ht,hu,hm,h⟩
  have ub (i : Fin n) : r i ≤ b i := by
    apply (le_div_iff₀ (C.positive i)).mpr
    rw [mul_comm]
    exact (single_le_sum (f := fun j => C.π j*r j)
      (fun j _ => mul_nonneg (C.positive j).le (h j).1) (mem_univ i)).trans_eq hm
  have q (i : Fin n) := box ht hu (h i).1 (h i).2.2
  intro i
  have l := (add_le_add_left (ub i) 2).trans (hb i)
  exact abs_le.mpr ⟨(neg_le_neg l).trans (q i).1,(q i).2.trans l⟩

theorem feasible_compact : IsCompact C.feasible := by
  let b (i : Fin n) := 1/C.π i
  let a (i : Fin n) := b i + 2
  apply (isCompact_Icc (a := ((-a,0,0) : Point n)) (b := (a,1,b))).of_isClosed_subset C.feasible_closed
  rintro ⟨x,t,r⟩ ⟨_,ht,hu,hm,h⟩
  have ub (i : Fin n) : r i ≤ b i := by
    apply (le_div_iff₀ (C.positive i)).mpr
    rw [mul_comm]
    exact (single_le_sum (f := fun j => C.π j*r j)
      (fun j _ => mul_nonneg (C.positive j).le (h j).1) (mem_univ i)).trans_eq hm
  have q (i : Fin n) := box ht hu (h i).1 (h i).2.2
  exact ⟨⟨fun i => (neg_le_neg (add_le_add (ub i) (le_refl (2:ℝ)))).trans (q i).1,
    ht,fun i => (h i).1⟩,fun i => (q i).2.trans (add_le_add (ub i) le_rfl),hu,ub⟩

theorem minimizer : ∃ z ∈ C.feasible, IsMinOn C.cost C.feasible z := by
  have hc : Continuous C.cost := by
    unfold cost moment
    simp only [dotProduct,mulVec]
    fun_prop
  exact C.feasible_compact.exists_isMinOn ⟨_,C.feasible_zero⟩ hc.continuousOn

/-- Minimum of a compact quadratic program, with zero always feasible. -/
def negativePart := C.cost (C.minimizer.choose)

theorem minimum : IsLeast (C.cost '' C.feasible) C.negativePart := by
  obtain ⟨hz,h⟩ := C.minimizer.choose_spec
  refine ⟨⟨_,hz,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact h hy

theorem minimum_nonpos : C.negativePart ≤ 0 := by
  have h := C.minimum.2 (Set.mem_image_of_mem C.cost C.feasible_zero)
  simpa [cost,moment,dotProduct] using h

end
end PhyLean.Reversible
