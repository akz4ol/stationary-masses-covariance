import PhyLean.NegativeRoots

/-! Eliminate the scale from the three-state interior equations. -/
open Matrix Finset
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n)

def third (g : Fin n → ℝ) := C.mean fun i => g i ^ 3

def score (f : Fin n → ℝ) (i : Fin n) :=
  C.mean f * (1-C.harmonic f/f i)

theorem score_gradient {c : ℝ} {f : Fin n → ℝ} (h : C.critical c f)
  (i : Fin n) : 2*C.mean f*((C.H *ᵥ f) i - C.π i*C.mean f) =
      c*(C.π i + C.π i*C.score f i*(2*C.mean f) - C.π i*C.score f i^2) := by
    let m := C.mean f
    let g := C.score f
    have hl : m*(m-C.harmonic f) = 1 := h.2.1
    have d := h.2.2.2 i
    change 2*(C.H *ᵥ f) i - 2*m*C.π i =
      c*(C.π i*(m-C.harmonic f)+m*(C.π i-C.π i*C.harmonic f^2/f i^2)) at d
    rw [show C.score f i = m*(1-C.harmonic f/f i) from rfl]
    linear_combination m*d + c*C.π i*hl

theorem score_moments {c : ℝ} {f : Fin n → ℝ} (hc : c ≠ 0) (h : C.critical c f) :
    C.mean (C.score f) = 0 ∧ C.second (C.score f) = 1 := by
  let m := C.mean f
  let g := C.score f
  have hm : 0 < m := C.mean_pos h.1
  have hl : m*(m-C.harmonic f) = 1 := h.2.1
  have mg : C.mean g = 0 := by
    have e (i) : C.π i*g i = C.π i*m - C.π i/f i*(m*C.harmonic f) := by
      unfold g score m; ring
    unfold mean
    simp_rw [e]
    rw [sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,C.total]
    change 1*m-C.reciprocal f*(m*(1/C.reciprocal f)) = 0
    have hr := C.reciprocal_pos h.1
    field_simp
    ring
  have eq := C.score_gradient h
  have a : ∑ i, (C.H *ᵥ f) i = m := by
    simp only [mulVec,dotProduct]
    rw [sum_comm]
    simp_rw [← Finset.sum_mul,show ∀ j, ∑ i, C.H i j = C.π j from C.stationary]
    rfl
  have d := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [← Finset.mul_sum,sum_sub_distrib,a,← Finset.sum_mul,C.total,← Finset.mul_sum,
    sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,C.total] at d
  change 2*m*(m-1*m) = c*(1+C.mean g*(2*m)-C.second g) at d
  rw [mg] at d
  refine ⟨mg,?_⟩
  change C.second g = 1
  apply mul_left_cancel₀ hc
  linarith only [d]

theorem score_relations {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) (hl : C.loss f = 1)
    (i : Fin n) : C.score f i < C.mean f ∧
    (C.mean f - C.score f i)*(f i-C.mean f) = C.mean f*C.score f i-1 := by
  have hh : 0 < C.harmonic f := one_div_pos.mpr (C.reciprocal_pos hf)
  have hi := hf i
  have hm := C.mean_pos hf
  unfold score
  constructor
  · linarith only [mul_pos hm (div_pos hh hi)]
  · unfold loss at hl
    field_simp
    linear_combination -f i*hl

variable (D : Reversible 3)

def pairTerms (g : Fin 3 → ℝ) := g 0*g 1 + g 0*g 2 + g 1*g 2

def recoveryMean (g : Fin 3 → ℝ) := (1+pairTerms g)/D.third g

def recover (g : Fin 3 → ℝ) (i : Fin 3) :=
  (D.recoveryMean g ^ 2 - 1)/(D.recoveryMean g - g i)

private theorem tri (u : Fin 3 → ℝ) : ∑ i, u i = u 0+u 1+u 2 := by
  simp [Fin.sum_univ_succ,add_assoc]

set_option maxHeartbeats 800000 in
theorem three_identities (x g : Fin 3 → ℝ) (m : ℝ) (mx : D.mean x = 0)
    (mg : D.mean g = 0) (sg : D.second g = 1) (lt : ∀ i, g i < m)
    (e : ∀ i, (m-g i)*x i = m*g i-1) :
    D.mean (fun i => x i*g i^2) = 0 ∧ m*D.third g = 1+pairTerms g ∧ (D.third g = 0 → x = g) := by
  have t := D.total
  have a := e 0
  have b := e 1
  have c := e 2
  simp only [second,mean,tri] at mx mg sg t
  have h : D.mean (fun i => x i*g i) = 1 := by
    rw [mean,tri]
    linear_combination m*mx - m*mg + t - D.π 0*a - D.π 1*b - D.π 2*c
  have j : D.mean (fun i => x i*g i^2) = 0 := by
    rw [mean,tri] at h ⊢
    linear_combination m*h - m*sg + mg - D.π 0*g 0*a - D.π 1*g 1*b - D.π 2*g 2*c
  refine ⟨j,?_,?_⟩
  · simp only [mean,tri] at h j
    rw [third,mean,tri]
    unfold pairTerms
    linear_combination (m-g 0-g 1-g 2)*j + (g 0*g 1+g 0*g 2+g 1*g 2)*h -
      g 0*g 1*g 2*mx + sg - D.π 0*g 0^2*a - D.π 1*g 1^2*b - D.π 2*g 2^2*c
  intro z
  have l : ∑ i, D.π i*(m-g i)*(x i-g i)^2 = 0 := by
    simp only [third,mean,tri] at j z ⊢
    linear_combination j - z - mx + mg + D.π 0*(x 0-g 0)*a +
      D.π 1*(x 1-g 1)*b + D.π 2*(x 2-g 2)*c
  funext i
  have p (k) := mul_pos (D.positive k) (sub_pos.mpr (lt k))
  have v := (sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (p k).le (sq_nonneg (x k-g k)))).mp l i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left (p i).ne'))

theorem three_eliminate (x g : Fin 3 → ℝ) (m : ℝ) (mx : D.mean x = 0)
    (mg : D.mean g = 0) (sg : D.second g = 1) (lt : ∀ i, g i < m)
    (e : ∀ i, (m-g i)*x i = m*g i-1) :
    m*D.third g = 1+pairTerms g ∧ (D.third g = 0 → x = g) :=
  (D.three_identities x g m mx mg sg lt e).2

def threeRoots : Set ℝ := D.tangentRoots ∪ D.faceRoots ∪
  {c | ∃ g, D.mean g = 0 ∧ D.second g = 1 ∧ D.third g ≠ 0 ∧
    (∀ i, g i < D.recoveryMean g) ∧ D.critical c (D.recover g)}

theorem three_formula (h : ¬ D.H.PosSemidef) : IsLeast D.threeRoots D.negativePart := by
  have hn := (D.negative_sharp h).1
  have r := D.root_formula h
  constructor
  · rcases r.1 with e|⟨f,hf⟩
    · exact Or.inl e
    let x := fun i => f i-D.mean f
    let g := D.score f
    have mx : D.mean x = 0 := by
      simp only [mean,x,mul_sub,sum_sub_distrib,← Finset.sum_mul,D.total,one_mul,sub_self]
    obtain ⟨mg,sg⟩ := D.score_moments hn.ne hf
    have p := D.score_relations hf.1 hf.2.1
    obtain ⟨a,b⟩ := D.three_eliminate x g (D.mean f) mx mg sg
      (fun i => (p i).1) (fun i => (p i).2)
    by_cases z : D.third g = 0
    · left; left
      exact D.tangent_case (x := x) ((D.centered_moment f).trans hf.2.2.1)
        (by rw [b z]; exact sg.le) hn
    have eq : D.recoveryMean g = D.mean f := (div_eq_iff z).mpr a.symm
    have u : D.recover g = f := by
      funext i
      rw [recover,eq]
      apply (div_eq_iff (sub_pos.mpr (p i).1).ne').mpr
      linarith only [(p i).2]
    right
    exact ⟨g,mg,sg,z,fun i => eq.symm ▸ (p i).1,by rw [u]; exact hf⟩
  · rintro c (e|⟨g,_,_,_,_,a⟩)
    · exact r.2 (Or.inl e)
    exact r.2 (Or.inr ⟨_,a⟩)

end
end PhyLean.Reversible
