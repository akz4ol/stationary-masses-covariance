import PhyLean.NegativeCharts

/-! A homogeneous eliminant for the three-state interior stationary equations. -/
open Matrix Finset
namespace PhyLean.Reversible
noncomputable section
variable (C : Reversible 3)

def rhs5 (g : Fin 3 → ℝ) (i : Fin 3) :=
  C.π i*(C.third g*(C.second g-g i^2)+2*C.second g*(C.second g+pairTerms g)*g i)

def row5 (g : Fin 3 → ℝ) (j : Fin 3) :=
  C.H 0 j*C.rhs5 g 1 - C.H 1 j*C.rhs5 g 0

def det3 (a b c : Fin 3 → ℝ) :=
  a 0*(b 1*c 2-b 2*c 1) + a 1*(b 2*c 0-b 0*c 2) + a 2*(b 0*c 1-b 1*c 0)

def septic (g : Fin 3 → ℝ) :=
  det3 C.π (fun i => C.π i*g i^2) (C.row5 g)

private theorem vanish (a b c x : Fin 3 → ℝ) (ha : a ⬝ᵥ x = 0)
    (hb : b ⬝ᵥ x = 0) (hc : c ⬝ᵥ x = 0) (ne : x ≠ 0) : det3 a b c = 0 := by
  have tri (f : Fin 3 → ℝ) : ∑ i, f i = f 0+f 1+f 2 := by simp [Fin.sum_univ_succ,add_assoc]
  simp only [dotProduct,tri] at ha hb hc
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change x i ≠ 0 at hi
  apply mul_right_cancel₀ hi
  unfold det3
  fin_cases i
  · change _ * x 0 = 0 * x 0
    linear_combination (b 1*c 2-b 2*c 1)*ha+(c 1*a 2-c 2*a 1)*hb+(a 1*b 2-a 2*b 1)*hc
  · change _ * x 1 = 0 * x 1
    linear_combination (b 2*c 0-b 0*c 2)*ha+(c 2*a 0-c 0*a 2)*hb+(a 2*b 0-a 0*b 2)*hc
  · change _ * x 2 = 0 * x 2
    linear_combination (b 0*c 1-b 1*c 0)*ha+(c 0*a 1-c 1*a 0)*hb+(a 0*b 1-a 1*b 0)*hc

theorem septic_scale (g : Fin 3 → ℝ) (s : ℝ) :
    C.septic (fun i => s*g i) = s^7*C.septic g := by
  have a : C.second (fun i => s*g i) = s^2*C.second g := by
    simp only [second,mean,mul_pow,mul_left_comm (C.π _) (s^2),← Finset.mul_sum]
  have b : C.third (fun i => s*g i) = s^3*C.third g := by
    simp only [third,mean,mul_pow,mul_left_comm (C.π _) (s^3),← Finset.mul_sum]
  have e (i) : C.row5 (fun j => s*g j) i = s^5*C.row5 g i := by
    simp only [row5,rhs5,a,b,pairTerms]
    ring
  simp only [septic,det3,e]
  ring

theorem septic_critical {f : Fin 3 → ℝ} {q : ℝ} (hq : q ≠ 0) (hf : C.critical q f) :
    C.septic (C.score f) = 0 := by
  let x := fun i => f i-C.mean f
  let g := C.score f
  have mx : C.mean x = 0 := by
    simp only [mean,x,mul_sub,sum_sub_distrib,← Finset.sum_mul,C.total,one_mul,sub_self]
  obtain ⟨mg,sg⟩ := C.score_moments hq hf
  have p := C.score_relations hf.1 hf.2.1
  obtain ⟨j,a,_⟩ := C.three_identities x g (C.mean f) mx mg sg
    (fun i => (p i).1) (fun i => (p i).2)
  have ne : x ≠ 0 := by
    intro h
    have k : C.moment x = q := (C.centered_moment f).trans hf.2.2.1
    apply hq
    rw [← k,h]; simp [moment]
  refine vanish C.π (fun i => C.π i*g i^2) (C.row5 g) x mx ?_ ?_ ne
  · simpa only [mean,dotProduct,mul_assoc,mul_comm (g _) _,mul_comm (_ ^ 2) _] using j
  have b (i) : 2*C.mean f*C.third g*(C.H *ᵥ x) i = q*C.rhs5 g i := by
    have l : (C.H *ᵥ x) i = (C.H *ᵥ f) i - C.π i*C.mean f := by
      simp only [mulVec,dotProduct,x,mul_sub,sum_sub_distrib,← Finset.sum_mul,C.row]
    rw [l,rhs5,show C.second g = 1 from sg,← a]
    unfold g
    linear_combination C.third (C.score f)*C.score_gradient hf i
  have d : C.row5 g ⬝ᵥ x = (C.H *ᵥ x) 0*C.rhs5 g 1-(C.H *ᵥ x) 1*C.rhs5 g 0 := by
    simp only [row5,dotProduct,mulVec,Finset.sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [d]
  apply mul_left_cancel₀ hq
  linear_combination (C.H *ᵥ x) 1*b 0 - (C.H *ᵥ x) 0*b 1

def septicRoots : Set ℝ := C.tangentRoots ∪ C.faceRoots ∪
  {c | ∃ g, C.septic g = 0 ∧ C.mean g = 0 ∧ C.second g = 1 ∧ C.third g ≠ 0 ∧
    (∀ i, g i < C.recoveryMean g) ∧ C.critical c (C.recover g)}

theorem septic_formula (h : ¬ C.H.PosSemidef) : IsLeast C.septicRoots C.negativePart := by
  have hn := (C.negative_sharp h).1
  have r := C.root_formula h
  constructor
  · rcases r.1 with e|⟨f,hf⟩
    · exact Or.inl e
    let x := fun i => f i-C.mean f
    let g := C.score f
    have mx : C.mean x = 0 := by
      simp only [mean,x,mul_sub,sum_sub_distrib,← Finset.sum_mul,C.total,one_mul,sub_self]
    obtain ⟨mg,sg⟩ := C.score_moments hn.ne hf
    have p := C.score_relations hf.1 hf.2.1
    obtain ⟨a,b⟩ := C.three_eliminate x g (C.mean f) mx mg sg
      (fun i => (p i).1) (fun i => (p i).2)
    by_cases z : C.third g = 0
    · left; left
      exact C.tangent_case (x := x) ((C.centered_moment f).trans hf.2.2.1)
        (by rw [b z]; exact sg.le) hn
    have eq : C.recoveryMean g = C.mean f := (div_eq_iff z).mpr a.symm
    have u : C.recover g = f := by
      funext i
      rw [recover,eq]
      apply (div_eq_iff (sub_pos.mpr (p i).1).ne').mpr
      linarith only [(p i).2]
    right
    exact ⟨g,C.septic_critical hn.ne hf,mg,sg,z,fun i => eq.symm ▸ (p i).1,by rw [u]; exact hf⟩
  · rintro c (e|⟨g,_,_,_,_,_,a⟩)
    · exact r.2 (Or.inl e)
    exact r.2 (Or.inr ⟨_,a⟩)

theorem projective_cover {g : Fin 3 → ℝ} (mg : C.mean g = 0) (sg : C.second g = 1)
    (z : C.septic g = 0) :
    ∃ a b t : ℝ, (a = 1 ∨ (a = 0 ∧ b = 1)) ∧ t ≠ 0 ∧
      g = (fun i => t*C.direction a b i) ∧ C.septic (C.direction a b) = 0 := by
  have eq : C.π 0*g 0 + C.π 1*g 1 + C.π 2*g 2 = 0 := by
    simpa [mean,Fin.sum_univ_succ,add_assoc] using mg
  obtain ⟨t,ht,h⟩ : ∃ t : ℝ, t ≠ 0 ∧ (g 0 = t ∨ g 0 = 0 ∧ g 1 = t) := by
    by_cases h : g 0 = 0
    · refine ⟨g 1,?_,Or.inr ⟨h,rfl⟩⟩
      intro l
      have a : g 2 = 0 := (mul_eq_zero.mp (show C.π 2*g 2 = 0 by
        rw [h,l] at eq; linarith)).resolve_left (C.positive 2).ne'
      have k : g = 0 := by ext i; fin_cases i <;> simp [h,l,a]
      simp [k,second,mean] at sg
    exact ⟨_,h,Or.inl rfl⟩
  have d : g = fun i => t*C.direction (g 0/t) (g 1/t) i := by
    funext i
    fin_cases i
    · change g 0 = t*(g 0/t); field_simp
    · change g 1 = t*(g 1/t); field_simp
    change g 2 = t*(-(C.π 0*(g 0/t)+C.π 1*(g 1/t))/C.π 2)
    have hp := C.positive 2
    field_simp
    linarith
  refine ⟨g 0/t,g 1/t,t,by simp [div_eq_iff ht,h],ht,d,?_⟩
  rw [d] at z
  rw [septic_scale] at z
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ ht)

end
end PhyLean.Reversible
