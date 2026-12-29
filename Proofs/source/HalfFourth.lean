import HalfOrder
open Polynomial GenericSeven
namespace HalfMass
noncomputable section
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [CharZero K] {a b t : K}

theorem sumFactor (h : branch a b t) :
    V a b+T a b = -C a*C b*D a b*(X-C t)^2 := by
  have ht : t^2 = 1 := by rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hh : 2*(1-a-b)-1=2*a*b*(t-1) := by
    rcases h with ⟨u,rfl⟩ | ⟨u|u,rfl⟩
    · linear_combination -2*u
    · rw [u]; ring
    · rw [u]; ring
  have ht' : C t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
  have hh' := congrArg (C : K →+* K[X]) hh
  simp only [map_sub,map_ofNat,map_one,map_mul] at hh'
  unfold V T D
  linear_combination (1-C a-C b)*X*hh' + C a*C b*(1-C a-C b)*ht'

theorem noFourth (h : branch a b t) (ha : a ≠ 0) (hb : b ≠ 0) (hc : 1-a-b ≠ 0)
    (u : K[X]) (ne : u.eval t ≠ 0) (e : (V a b-u^2).eval t = 0)
    (d : (V a b-u^2).derivative.eval t ≠ 0) (k : K) (nk : k ≠ 0) :
    ¬ (X-C t)^4 ∣ C k*(J a b*(V a b-u^2)+2*V a b*(V a b+T a b)*u)*(V a b-u^2) := by
  obtain ⟨z,w,v,_⟩ := atHalf h
  obtain ⟨f,r,l⟩ := firstOrder z
  obtain ⟨g,m,_⟩ := firstOrder (l.trans w)
  obtain ⟨p,bp,ep⟩ := firstOrder e
  have t₁ : J a b = (X-C t)^2*g := by rw [r,m,sq,mul_assoc]
  let S := C k*(g*(X-C t)*p+2*V a b*(-C a*C b*D a b)*u)*p
  intro bad
  have dv : (X-C t)^3*(X-C t) ∣ (X-C t)^3*S := by
    rw [← pow_succ]
    rw [sumFactor h,t₁,bp] at bad
    convert bad using 1
    unfold S; ring
  have n : X-C t ∣ S := (mul_dvd_mul_iff_left (pow_ne_zero 3 (X_sub_C_ne_zero t))).mp dv
  have a₁ := (dvd_iff_isRoot.mp n).eq_zero
  simp only [S,D,eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_neg,eval_one,eval_ofNat,
    sub_self,mul_zero,zero_mul,zero_add,v,ep] at a₁
  exact (mul_ne_zero (mul_ne_zero nk (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) (pow_ne_zero _ hc)) (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hb) hc)) ne)) d) a₁
#print axioms noFourth
end
end HalfMass
