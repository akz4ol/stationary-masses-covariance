import RootFrame
open Polynomial Finset Module
namespace HeightCount
noncomputable section
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

variable {p : ℚ[X]} (f : Frame p)
local notation "E" => Polynomial.SplittingField p
local instance ng (p : ℚ[X]) : Normal ℚ p.SplittingField := by
  have : IsSplittingField ℚ p.SplittingField p := Polynomial.IsSplittingField.splittingField _
  exact Normal.of_isSplittingField p
local instance ig (p : ℚ[X]) : IsGalois ℚ p.SplittingField := { }

def lab (y : Labels) (g : G) := MvPolynomial.aeval f.z (MvPolynomial.rename g y)
theorem equivariant (y : Labels) (σ : Gal(E/ℚ)) (g : G) :
    σ (lab f y g) = lab f y (f.perm σ * g) := by
  have a : σ.toAlgHom.comp (MvPolynomial.aeval f.z : Labels →ₐ[ℚ] E) =
      (MvPolynomial.aeval f.z).comp (MvPolynomial.rename (f.perm σ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.rename_X,
      AlgEquiv.coe_toAlgHom,f.moves]
  have t := DFunLike.congr_fun a (MvPolynomial.rename g y)
  simp only [AlgHom.comp_apply,MvPolynomial.rename_rename,AlgEquiv.coe_toAlgHom] at t
  exact t

theorem cardinal : Fintype.card Gal(E/ℚ) = finrank ℚ E := by
  rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank]

def specRes (y : Labels) := (resolvent y).map (MvPolynomial.aeval f.z).toRingHom
theorem specProd (y : Labels) :
    specRes f y = ∏ s ∈ proper, (X - C (∑ g ∈ s, lab f y g)) := by
  simp only [specRes,resolvent,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C]
  apply prod_congr rfl
  intro s _
  rw [orbitSum,map_sum]
  rfl

theorem small (y : Labels) (lt : finrank ℚ E < 5040) :
    ∃ q : ℚ, eval (algebraMap ℚ E q) (specRes f y) = 0 := by
  let s := (univ : Finset Gal(E/ℚ)).image f.perm
  have hs : s ∈ proper := by
    refine mem_filter.mpr ⟨mem_univ _,⟨_,mem_image_of_mem _ (mem_univ 1)⟩,fun h => ?_⟩
    have eq : s.card = finrank ℚ E := by
      rw [show s = _ from rfl,card_image_of_injective _ f.faithful,card_univ,cardinal]
    rw [h,card_univ,Fintype.card_perm,Fintype.card_fin] at eq
    exact (by decide : ¬ Nat.factorial 7 < 5040) (eq.trans_lt lt)
  have j : ∑ g ∈ s, lab f y g ∈ (⊥ : IntermediateField ℚ E) := by
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro σ
    unfold s
    rw [sum_image f.faithful.injOn,map_sum]
    simp only [equivariant,← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun g => lab f y (f.perm g))
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp j
  refine ⟨q,?_⟩
  rw [specProd,eval_prod]
  exact prod_eq_zero hs (by rw [eval_sub,eval_X,eval_C,hq,sub_self])

theorem anchor (big : 5040 ≤ finrank ℚ E) :
    ∃ y : Labels, (specRes f y).Separable ∧ ∀ q : ℚ,
      eval (algebraMap ℚ E q) (specRes f y) ≠ 0 := by
  have onto : Function.Surjective f.perm := by
    apply ((Fintype.bijective_iff_injective_and_card f.perm).mpr ⟨f.faithful,
      le_antisymm (Fintype.card_le_of_injective _ f.faithful) ?_⟩).2
    rw [cardinal,Fintype.card_perm,Fintype.card_fin]
    exact big
  let e := MulEquiv.ofBijective f.perm ⟨f.faithful,onto⟩
  let b := (IsGalois.normalBasis ℚ E).reindex e.toEquiv
  obtain ⟨y,hy⟩ := f.onto ((IsGalois.normalBasis ℚ E) 1)
  have be (g : G) : lab f y g = b g := by
    obtain ⟨σ,rfl⟩ := onto g
    have t := equivariant f y σ 1
    have r : lab f y 1 = (IsGalois.normalBasis ℚ E) 1 := by
      unfold lab
      rw [show (1:G) = Equiv.refl Seven from rfl]
      simpa using hy
    rw [r,mul_one,← IsGalois.normalBasis_apply] at t
    rw [← t]
    change _ = b (e.toEquiv σ)
    simp [b]
  have inj : Function.Injective (fun s : Finset G => ∑ g ∈ s, lab f y g) := by
    intro s t eq
    ext i
    have a := congrArg (fun v => b.repr v i) eq
    simp [be,map_sum,Finsupp.finsetSum_apply,Finsupp.single_apply] at a
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht] at a ⊢
  refine ⟨y,?_,?_⟩
  · rw [specProd]
    exact separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ e => inj e)
  · intro q eq
    rw [specProd,eval_prod,prod_eq_zero_iff] at eq
    obtain ⟨s,hs,r⟩ := eq
    rw [eval_sub,eval_C,eval_X,sub_eq_zero] at r
    obtain ⟨_,⟨g,hg⟩,ne⟩ := mem_filter.mp hs
    apply ne
    apply eq_univ_of_forall
    intro i
    obtain ⟨σ,hσ⟩ := onto (i*g⁻¹)
    have j : s.map (Equiv.mulLeft (f.perm σ)).toEmbedding = s := by
      apply inj
      dsimp only
      rw [sum_map,← r]
      have a := congrArg σ r
      rw [σ.commutes,map_sum] at a
      simp only [equivariant] at a
      exact a.symm
    rw [← j]
    exact mem_map.mpr ⟨g,hg,by change f.perm σ * g = i; rw [hσ,inv_mul_cancel_right]⟩
end
end HeightCount
