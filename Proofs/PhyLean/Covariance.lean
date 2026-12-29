import PhyLean.Reversible

/-! Sharp one-step covariance at fixed transition matrix and stationary law. -/
open Finset Matrix
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n) (pd : C.H.PosDef) {c : ℝ}

def system : InversePositive n where
  A := C.H⁻¹
  pd := pd.inv
  inv_nonneg := by
    rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp pd.isUnit)]
    intro i j
    exact mul_nonneg (C.positive i).le (C.nonneg i j)

theorem inverse : (C.system pd).A⁻¹ = C.H :=
  nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp pd.isUnit)

theorem profile : (C.system pd).p = C.π := by
  rw [InversePositive.p,C.inverse]
  funext i
  simp [mulVec,dotProduct,C.row]

theorem mass_one : (C.system pd).mass = 1 := by
  rw [InversePositive.mass,C.profile,C.total]

def d := univ.sup' (show (univ : Finset (Fin n)).Nonempty from
  ⟨⟨0,C.size⟩,mem_univ _⟩) (fun i => C.H⁻¹ i i)

def coeff := 1 / (C.d-1)

include pd in
theorem d_gt_one (hn : 2 ≤ n) : 1 < C.d := by
  have z := (C.system pd).mass_scale (d := C.d) hn
    (fun i => le_sup' (fun j => C.H⁻¹ j j) (mem_univ i))
  rwa [C.mass_one,mul_one] at z

include pd in
theorem coordinate (f : Fin n → ℝ) (i : Fin n) :
    (f i-C.mean f)^2 ≤ (C.H⁻¹ i i-1)*C.cov f := by
  have z := (C.system pd).centered i f
  rw [C.mass_one,C.profile,C.inverse,one_mul,mul_one,one_mul] at z
  exact z

theorem trial_iff : C.Normalized c ↔ (C.system pd).TrialValid 1 (1+c) := by
  let S := C.system pd
  have mass : S.mass = 1 := C.mass_one pd
  have p : S.p = C.π := C.profile pd
  have bridge (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (ht : ∑ i, w i = 1) :
      S.T w * (1 + (1+c)*S.dev w (1/S.mass)) ≤ 1/S.mass*1*S.R w ↔
        c*(C.mean (S.trial w)*(C.mean (S.trial w)-1)) ≤ C.cov (S.trial w) := by
    have a : C.mean (S.trial w) = S.T w := by
      unfold mean InversePositive.trial InversePositive.T
      rw [p]
      apply sum_congr rfl
      intro i _
      ring
    have b : C.moment (S.trial w) = S.R w := by
      unfold moment InversePositive.R
      rw [show S.A⁻¹ = C.H from C.inverse pd]
    have e : 1 + S.dev w 1 = S.T w := by
      simpa [InversePositive.T] using S.expanded hw ht (D := 1) (by rw [mass,one_mul])
    rw [cov,b,a,mass,div_one,mul_one,one_mul,← e]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h w hw ht
    apply (bridge w hw ht).mpr
    apply h
    · exact fun i => div_pos (S.pos i) (hw i)
    · unfold reciprocal InversePositive.trial
      rw [p,← ht]
      apply sum_congr rfl
      intro i _
      have a := C.positive i
      have b := hw i
      field_simp
  · intro h f hf he
    let w := fun i => C.π i / f i
    have hw (i) : 0 < w i := div_pos (C.positive i) (hf i)
    have ht : ∑ i, w i = 1 := he
    have z := (bridge w hw ht).mp (h w hw ht)
    have eq : S.trial w = f := by
      funext i
      unfold InversePositive.trial w
      rw [p]
      have a := C.positive i
      have b := hf i
      field_simp
    rwa [eq] at z

include pd in
theorem normalized_sharp (hn : 2 ≤ n) :
    IsGreatest {c | C.Normalized c} C.coeff := by
  have z := (C.system pd).trial_sharp hn zero_lt_one
  have e : (C.system pd).best ((C.system pd).maxDiag C.size) = 1+C.coeff := by
    rw [InversePositive.best,C.mass_one,mul_one]
    change C.d/(C.d-1) = 1 + 1/(C.d-1)
    have h := sub_pos.mpr (C.d_gt_one pd hn)
    field_simp
    ring
  rw [e] at z
  exact ⟨(C.trial_iff pd).mpr z.1,fun _ h =>
    le_of_add_le_add_left (z.2 ((C.trial_iff pd).mp h))⟩

include pd in
theorem sharp (hn : 2 ≤ n) : IsGreatest {c | C.Valid c} C.coeff :=
  ⟨C.normalized_iff.mp (C.normalized_sharp pd hn).1,
    fun _ h => (C.normalized_sharp pd hn).2 (C.normalized_iff.mpr h)⟩

include pd in
theorem covariance_bound (hn : 2 ≤ n) {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) :
    C.mean f * (C.mean f - C.harmonic f) / (C.d-1) ≤ C.cov f := by
  rw [div_eq_inv_mul]
  simpa only [coeff,one_div,loss] using (show C.Valid C.coeff from (C.sharp pd hn).1) f hf

end
end PhyLean.Reversible
