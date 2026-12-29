import PhyLean.MatrixTrial

/-! Finite reversible chains in row-stochastic convention. The stationary
law has full support. No irreducibility or spectral assumption is built in. -/
open Finset Matrix
namespace PhyLean

structure Reversible (n : ℕ) where
  π : Fin n → ℝ
  P : Matrix (Fin n) (Fin n) ℝ
  positive : ∀ i, 0 < π i
  total : ∑ i, π i = 1
  nonneg : ∀ i j, 0 ≤ P i j
  stochastic : ∀ i, ∑ j, P i j = 1
  balance : ∀ i j, π i * P i j = π j * P j i

namespace Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n) {f : Fin n → ℝ} {c : ℝ}

/-- Joint law of successive states at stationarity. -/
def H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C.π i * C.P i j

def mean (f : Fin n → ℝ) := ∑ i, C.π i * f i
def reciprocal (f : Fin n → ℝ) := ∑ i, C.π i / f i
def harmonic (f : Fin n → ℝ) := 1 / C.reciprocal f
def moment (f : Fin n → ℝ) := f ⬝ᵥ (C.H *ᵥ f)
def cov (f : Fin n → ℝ) := C.moment f - C.mean f ^ 2
def loss (f : Fin n → ℝ) := C.mean f * (C.mean f - C.harmonic f)
def Valid (c : ℝ) : Prop := ∀ f, (∀ i, 0 < f i) → c*C.loss f ≤ C.cov f
def Normalized (c : ℝ) : Prop := ∀ f, (∀ i, 0 < f i) → C.reciprocal f = 1 →
  c*(C.mean f * (C.mean f - 1)) ≤ C.cov f

include C in
theorem size : 0 < n := by
  by_contra! e
  have h := C.total
  obtain rfl := Nat.eq_zero_of_le_zero e
  simp at h

theorem row (i : Fin n) : ∑ j, C.H i j = C.π i := by
  simp [H, ← Finset.mul_sum, C.stochastic]

theorem stationary (j : Fin n) : ∑ i, C.π i * C.P i j = C.π j := by
  simp_rw [fun i => C.balance i j]
  rw [← Finset.mul_sum, C.stochastic, mul_one]

theorem hermitian : C.H.IsHermitian := by
  show C.Hᴴ = C.H
  ext i j
  simpa [H] using C.balance j i

theorem mean_pos (hf : ∀ i, 0 < f i) : 0 < C.mean f :=
  sum_pos (fun i _ => mul_pos (C.positive i) (hf i)) ⟨⟨0,C.size⟩,mem_univ _⟩

theorem reciprocal_pos (hf : ∀ i, 0 < f i) : 0 < C.reciprocal f :=
  sum_pos (fun i _ => div_pos (C.positive i) (hf i)) ⟨⟨0,C.size⟩,mem_univ _⟩

theorem shift (f : Fin n → ℝ) (a : ℝ) :
    C.moment (fun i => f i + a) = C.moment f + 2*a*C.mean f + a^2 := by
  let u : Fin n → ℝ := fun _ => 1
  have h : C.H *ᵥ u = C.π := by
    funext i
    simp [mulVec,dotProduct,u,C.row]
  have h1 : u ⬝ᵥ (C.H *ᵥ f) = C.mean f := by
    have tr : C.Hᵀ = C.H := by ext i j; exact C.balance j i
    rw [dotProduct_mulVec,← mulVec_transpose,tr,h]
    rfl
  have h2 : f ⬝ᵥ (C.H *ᵥ u) = C.mean f := by rw [h,dotProduct_comm]; rfl
  have h3 : u ⬝ᵥ (C.H *ᵥ u) = 1 := by rw [h]; simp [dotProduct,u,C.total]
  have e : (fun i => f i + a) = f + a • u := by ext; simp [u]
  rw [e]
  unfold moment
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,h1,h2,h3]
  ring

theorem mean_shift (f : Fin n → ℝ) (a : ℝ) :
    C.mean (fun i => f i + a) = C.mean f + a := by
  simp only [mean, mul_add, sum_add_distrib, ← Finset.sum_mul,C.total,one_mul]

theorem cov_shift (f : Fin n → ℝ) (a : ℝ) :
    C.cov (fun i => f i + a) = C.cov f := by
  rw [cov,C.shift,C.mean_shift,cov]; ring

theorem centered_moment (f : Fin n → ℝ) :
    C.moment (fun i => f i - C.mean f) = C.cov f := by
  simp only [sub_eq_add_neg]
  rw [C.shift,cov]; ring

theorem covariance (f : Fin n → ℝ) :
    C.cov f = ∑ i, ∑ j, C.π i * C.P i j * (f i - C.mean f) * (f j - C.mean f) := by
  rw [← C.centered_moment]
  unfold moment dotProduct
  apply sum_congr rfl
  intro i _
  simp only [mulVec,dotProduct,Finset.mul_sum,H,of_apply]
  apply sum_congr rfl
  intro j _
  ring

theorem harmonic_identity (hf : ∀ i, 0 < f i) :
    C.mean f - C.harmonic f = ∑ i, C.π i / f i * (f i-C.harmonic f)^2 := by
  have e (i : Fin n) : C.π i / f i * (f i-C.harmonic f)^2 =
      C.π i*f i - C.π i*(2*C.harmonic f) + C.π i / f i * C.harmonic f^2 := by
    have hi := hf i
    field_simp
    ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,C.total]
  change C.mean f - C.harmonic f = C.mean f - 1*(2*C.harmonic f) +
    C.reciprocal f*C.harmonic f^2
  have r := C.reciprocal_pos hf
  unfold harmonic
  field_simp
  ring

theorem loss_nonneg (hf : ∀ i, 0 < f i) : 0 ≤ C.loss f := by
  unfold loss
  rw [C.harmonic_identity hf]
  exact mul_nonneg (C.mean_pos hf).le (sum_nonneg fun i _ =>
    mul_nonneg (div_pos (C.positive i) (hf i)).le (sq_nonneg _))

theorem constant_of_loss (hf : ∀ i, 0 < f i) (e : C.loss f = 0) (i : Fin n) :
    f i = C.harmonic f := by
  have h := (mul_eq_zero.mp e).resolve_left (C.mean_pos hf).ne'
  rw [C.harmonic_identity hf] at h
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (div_pos (C.positive j) (hf j)).le (sq_nonneg (f j-C.harmonic f)))).mp h i
      (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp z).resolve_left (div_pos (C.positive i) (hf i)).ne'))

theorem normalized_iff : C.Normalized c ↔ C.Valid c := by
  constructor
  · intro h f hf
    let r := C.reciprocal f
    have hr : 0 < r := C.reciprocal_pos hf
    let y (i : Fin n) := r*f i
    have a : C.reciprocal y = 1 := by
      change (∑ i, C.π i / (r*f i)) = 1
      simp_rw [show ∀ i, C.π i / (r*f i) = C.π i / f i / r from fun i => by rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]; ring ]
      rw [← Finset.sum_div]
      exact div_self hr.ne'
    have b : C.mean y = r*C.mean f := by
      unfold mean y
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    have m : C.moment y = r^2*C.moment f := by
      change (r • f) ⬝ᵥ (C.H *ᵥ (r • f)) = _
      rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,moment]
      ring
    have z := h y (fun i => mul_pos hr (hf i)) a
    rw [cov,b,m] at z
    have e : r*C.harmonic f = 1 := mul_one_div_cancel hr.ne'
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    unfold loss cov
    linear_combination z - c*r*C.mean f*e
  · intro h f hf e
    simpa [loss,harmonic,e] using h f hf

end
end Reversible
end PhyLean
