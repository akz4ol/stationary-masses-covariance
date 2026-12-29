import Bounds
open Matrix Finset IntermediateField
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n)

/-- Project onto the rationals, with no continuity assumption. -/
private theorem projection : ∃ L : ℝ →ₗ[ℚ] ℝ, (∀ x, L x ∈ BaseQ) ∧
    (∀ x ∈ BaseQ, L x = x) ∧ (∀ a ∈ BaseQ, ∀ x, L (a*x) = a*L x) := by
  let f := Algebra.linearMap ℚ ℝ
  obtain ⟨g,e⟩ := LinearMap.exists_leftInverse_of_injective f
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  refine ⟨f.comp g,fun x => IntermediateField.mem_bot.mpr ⟨g x,rfl⟩,?_,?_⟩
  · intro x k
    obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp k
    change f ((g.comp f) a) = f a
    rw [e]; rfl
  intro a k x
  obtain ⟨b,rfl⟩ := IntermediateField.mem_bot.mp k
  rw [← Algebra.smul_def,map_smul,Algebra.smul_def]

private theorem projected (r : C.RationalJoint) (L : ℝ →ₗ[ℚ] ℝ)
    (m : ∀ a ∈ BaseQ, ∀ x, L (a*x) = a*L x) (x : Fin n → ℝ) (i) :
    (C.H *ᵥ (L ∘ x)) i = L ((C.H *ᵥ x) i) := by
  simp only [mulVec,dotProduct,map_sum,Function.comp_apply,m _ (r _ _)]

theorem rational_face (r : C.RationalJoint) {c : ℝ} (h : c ∈ C.faceRoots) :
    c ∈ BaseQ := by
  obtain ⟨u,hu,t,_,e⟩ := h
  obtain ⟨L,w,f,m⟩ := projection
  have v : C.mean (L ∘ u) = 1 := by
    have a := congrArg L t
    simp only [mean,map_sum,m _ (C.rat_mass r _),f _ (one_mem BaseQ)] at a
    exact a
  have b : u ⬝ᵥ (C.H *ᵥ (L ∘ u)) = L (1+c) := by
    calc
      _ = ∑ i, C.π i*u i*L (1+c) := by
        apply sum_congr rfl
        intro i _
        rw [C.projected r L m]
        rcases (hu i).eq_or_lt with k|k
        · rw [← k]; ring
        rw [e i k,mul_comm (1+c),m _ (C.rat_mass r i)]
        ring
      _ = _ := by rw [← Finset.sum_mul,← mean,t,one_mul]
  have a : (L ∘ u) ⬝ᵥ (C.H *ᵥ u) = 1+c := by
    calc
      _ = ∑ i, C.π i*(L ∘ u) i*(1+c) := by
        apply sum_congr rfl
        intro i _
        rcases (hu i).eq_or_lt with k|k
        · simp [← k]
        rw [e i k]; ring
      _ = _ := by rw [← Finset.sum_mul,← mean,v,one_mul]
  have tr : C.Hᵀ = C.H := by ext i j; exact C.balance j i
  rw [dotProduct_mulVec,← mulVec_transpose,tr,dotProduct_comm,a] at b
  have d := w (1+c)
  rw [← b] at d
  simpa using sub_mem d (one_mem BaseQ)

theorem rational_positive (r : C.RationalJoint) (pd : C.H.PosDef) :
    C.coeff ∈ BaseQ := by
  obtain ⟨L,w,f,m⟩ := projection
  have diag (j : Fin n) : C.H⁻¹ j j ∈ BaseQ := by
    let u := fun i => C.H⁻¹ i j
    have a (i) : (C.H *ᵥ u) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      change (C.H * C.H⁻¹) i j = _
      rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp pd.isUnit)]
    have b : L ∘ u = u := by
      apply Matrix.mulVec_injective_of_isUnit pd.isUnit
      ext i
      rw [C.projected r L m,a,Matrix.one_apply]
      split
      · exact f _ (one_mem _)
      exact map_zero _
    have e : L (u j) = u j := congrFun b j
    have p := w (u j); rw [e] at p; exact p
  unfold coeff d
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup'
    (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0,C.size⟩,mem_univ _⟩)
    (fun i => C.H⁻¹ i i)
  rw [e]
  exact div_mem (one_mem _) (sub_mem (diag i) (one_mem _))

end
end PhyLean.Reversible
