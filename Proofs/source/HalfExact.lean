import HalfFourth
open Polynomial GenericSeven
namespace HalfMass
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {K : Type} [Field K] [CharZero K] {a b t : K}

omit [CharZero K] in
theorem diff1 (a b : K) :
    chart ![a,b,0,0,0] - chart ![a,b,0,0,1] =
      C (a*a)*(J a b*(V a b-D a b^2)+2*V a b*(V a b+T a b)*D a b)*(V a b-D a b^2) := by
  simp [chart,V,J,T,D]; ring

omit [CharZero K] in
theorem diff2 (a b : K) :
    chart ![a,b,0,0,0] - chart ![a,b,0,1,0] =
      C (b*b)*(J a b*(V a b-(D a b*X)^2)+2*V a b*(V a b+T a b)*(D a b*X))*
        (V a b-(D a b*X)^2) := by
  simp [chart,V,J,T,D]; ring

theorem exactCubic (h : branch a b t) (ha : a ≠ 0) (hb : b ≠ 0) (hc : 1-a-b ≠ 0) :
    (∀ l m n, (X-C t)^3 ∣ chart ![a,b,l,m,n]) ∧
    ¬ ∀ l m n, (X-C t)^4 ∣ chart ![a,b,l,m,n] := by
  refine ⟨fun _ _ _ => cubic h,?_⟩
  intro bad
  rcases choice h hb hc with x|y
  · have e := dvd_sub (bad 0 0 0) (bad 0 0 1)
    rw [diff1] at e
    apply noFourth h ha hb hc (D a b) (by simpa [D] using hc) _ x _ (mul_ne_zero ha ha) e
    rw [eval_sub,eval_pow,(atHalf h).2.2.1]
    simp [D]
  have e := dvd_sub (bad 0 0 0) (bad 0 1 0)
  rw [diff2] at e
  apply noFourth h ha hb hc (D a b*X) _ (atHalf h).2.2.2 y _ (mul_ne_zero hb hb) e
  rw [eval_mul,eval_X]
  apply mul_ne_zero (by simpa [D] using hc)
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
#print axioms exactCubic
end
end HalfMass
