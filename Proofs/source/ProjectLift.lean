import ProjectDerivative
open Polynomial Finset HeightDet
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2200000
variable {a b c x y m : ℤ}
theorem fitScale (h : a ≡ x*c [ZMOD m]) (g : b ≡ y*c [ZMOD m]) (w : FitIdx → ℤ) :
    evalFit w a b c ≡ evalFit w x y 1*c^51 [ZMOD m] := by
  rw [Int.modEq_iff_dvd,evalFit,evalFit,sum_mul,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have t : mon a b c i ≡ mon (x*c) (y*c) c i [ZMOD m] :=
    ((h.pow _).mul (g.pow _)).mul_right _
  have e : mon x y 1 i*w i*c^51 = mon (x*c) (y*c) c i*w i := by
    have r := congrArg (fun k : ℕ => c^k) (monSize i)
    simp only [pow_add] at r
    rw [← r]; simp only [mon,mul_pow,one_pow]; ring
  rw [e]
  exact Int.modEq_iff_dvd.mp (t.mul_right _)

theorem testScale (h : a ≡ x*c [ZMOD m]) (g : b ≡ y*c [ZMOD m]) (w : BasisIdx → ℤ) :
    evalTest w a b c ≡ evalTest w x y 1*c^50 [ZMOD m] := by
  rw [Int.modEq_iff_dvd,evalTest,evalTest,sum_mul,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have t : term a b c i ≡ term (x*c) (y*c) c i [ZMOD m] :=
    ((h.pow _).mul (g.pow _)).mul_right _
  have e : term x y 1 i*w i*c^50 = term (x*c) (y*c) c i*w i := by
    have r := congrArg (fun k : ℕ => c^k) (sizeEq i)
    simp only [pow_add] at r
    rw [← r]; simp only [term,mul_pow,one_pow]; ring
  rw [e]
  exact Int.modEq_iff_dvd.mp (t.mul_right _)

theorem liftFit {w : FitIdx → ℤ} (h : evalFit w a b c = 0) {p : ℕ} (hp : p.Prime)
    (nz : ((c*evalTest (slope w) a b c : ℤ) : ZMod p) ≠ 0) :
    ∃ x y, Fit (equation w) p a b c x y := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Int.cast_mul,mul_ne_zero_iff] at nz
  have cop : IsCoprime (p:ℤ) c := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast]
    apply hp.coprime_iff_not_dvd.mpr
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact nz.1
  have k : IsCoprime ((p:ℤ)^316) c := cop.pow_left
  obtain ⟨u,v,e⟩ := k
  have t (i : ℤ) : i ≡ i*v*c [ZMOD (p:ℤ)^316] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨i*u*(-1),by linear_combination i*e⟩
  refine ⟨a*v,b*v,t a,t b,?_,?_⟩
  · have l := Int.modEq_iff_dvd.mp (fitScale (t a) (t b) w)
    rw [h,sub_zero] at l
    rw [eqValue]
    exact (cop.pow_left.pow_right).dvd_of_dvd_mul_right l
  · intro m
    rw [slopeValue] at m
    apply nz.2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at m ⊢
    have l := Int.modEq_iff_dvd.mp (testScale (t a) (t b) (slope w))
    have r := dvd_trans (dvd_pow_self _ (by decide : 316 ≠ 0)) l
    exact (dvd_sub_right (dvd_mul_of_dvd_left m _)).mp r
#print axioms liftFit
end
end TraceSeven.Projective
