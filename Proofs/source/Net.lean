import Directions
open Polynomial GenericSeven
namespace FixedMass
noncomputable section
variable {K : Type} [Field K] {a b c x y z : K}
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

theorem rotateNet (u : Mass a b c) (m : a*x+b*y+c*z=0) (l i k : K) :
    net a b c x y z l i k = net b c a y z x k l i := by
  let v := V a b c x y z
  let j := J a b c x y z
  let t := T x y z
  have rotV : V b c a y z x = v := by unfold v V; ring
  have rotJ : J b c a y z x = j := by unfold j J; ring
  have rotT : T y z x = t := by unfold t T; ring
  let r := a*B v j t x
  let s := b*B v j t y
  have e : c*B v j t z = -(r+s) := by
    have hv : a*x^2+(b*y^2+c*z^2) = v := rfl
    unfold r s B
    linear_combination v*j*u.total - j*hv + 2*v*(v+t)*m
  unfold net
  rw [rotV,rotJ,rotT]
  dsimp only
  rw [e]
  unfold r s v j t
  ring

theorem singleton (u : Mass a b c) (l i k : K) :
    net a b c c c (c-1) (a*b+l) (a*c+i) (b*c+k) =
      c^3*(1-c)*(2*c-1)^2*((a+b)^2*l+b^2*i+a^2*k) := by
  have d : B (V a b c c c (c-1)) (J a b c c c (c-1)) (T c c (c-1)) c =
      (1-c)*(2*c-1)*c^2 := by
    have eq : b=1-a-c := by linear_combination u.total
    rw [eq]
    unfold B V J T
    ring
  unfold net
  dsimp only
  rw [d]
  rw [show b=1-a-c by linear_combination u.total]
  ring

theorem rankSystem [CharZero K] (u : Mass a b c) {l i k : K}
    (p : (a+b)^2*l+b^2*i+a^2*k=0)
    (q : (b+c)^2*k+c^2*l+b^2*i=0)
    (r : (c+a)^2*i+a^2*k+c^2*l=0) : l=0 ∧ i=0 ∧ k=0 := by
  have step {a b c l i k : K} (w : Mass a b c)
      (p : (a+b)^2*l+b^2*i+a^2*k=0)
      (q : (b+c)^2*k+c^2*l+b^2*i=0)
      (r : (c+a)^2*i+a^2*k+c^2*l=0) : l=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:K)≠0)
      w.na) w.nb) w.nc)
    have det : (a+b)^2*((c+a)^2*(b+c)^2-a^2*b^2)
        - b^2*c^2*((b+c)^2-a^2) - a^2*c^2*((c+a)^2-b^2) = 2*a*b*c := by
      rw [show c = 1-a-b by linear_combination w.total]
      ring
    linear_combination ((c+a)^2*(b+c)^2-a^2*b^2)*p -
      b^2*((b+c)^2-a^2)*r - a^2*((c+a)^2-b^2)*q - l*det
  exact ⟨step u p q r,step u.rot.rot r p q,step u.rot q r p⟩

def P (a b c l i k : K) := chart ![a,b,a*b+l,a*c+i,b*c+k]

theorem affine (u : Mass a b c) (l i k s : K) :
    (P a b c l i k).eval s =
    net a b c c (c*s) (-(a+b*s)) (a*b+l) (a*c+i) (b*c+k) := by
  simp only [P,chart,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    eval_add,eval_sub,eval_mul,eval_pow,eval_neg,eval_X,eval_C,eval_one,
    eval_ofNat,show 1-a-b=c by linear_combination -u.total]
  rfl

theorem scale (a b c x y z l i k t : K) :
    net a b c (t*x) (t*y) (t*z) l i k = t^7*net a b c x y z l i k := by
  have vv : V a b c (t*x) (t*y) (t*z) = t^2*V a b c x y z := by unfold V; ring
  have jj : J a b c (t*x) (t*y) (t*z) = t^3*J a b c x y z := by unfold J; ring
  have tt : T (t*x) (t*y) (t*z) = t^2*T x y z := by unfold T; ring
  have bb (v j w r : K) : B (t^2*v) (t^3*j) (t^2*w) (t*r) = t^5*B v j w r := by
    unfold B; ring
  unfold net
  rw [vv,jj,tt]
  dsimp only
  rw [bb,bb]
  ring

theorem scaled (u : Mass a b c) (l i k : K) (m : a*x+b*y+c*z=0) (h : x ≠ 0) :
    net a b c x y z (a*b+l) (a*c+i) (b*c+k) =
      (x/c)^7*(P a b c l i k).eval (y/x) := by
  rw [affine u,← scale]
  have nc := u.nc
  rw [div_mul_cancel₀ _ nc,show x/c*(c*(y/x))=y by field_simp,
    show x/c*(-(a+b*(y/x)))=z by field_simp; linear_combination -m]

theorem rank [CharZero K] (u : Mass a b c) (l i k : K) (h : P a b c l i k = 0) :
    l=0 ∧ i=0 ∧ k=0 := by
  have z (x y z : K) (m : a*x+b*y+c*z=0) (hx : x ≠ 0) :
      net a b c x y z (a*b+l) (a*c+i) (b*c+k) = 0 := by
    rw [scaled u l i k m hx,h,eval_zero,mul_zero]
  have aux {a b c l i k : K} (w : Mass a b c)
      (s : net a b c c c (c-1) (a*b+l) (a*c+i) (b*c+k) = 0) :
      (a+b)^2*l+b^2*i+a^2*k=0 := by
    rw [singleton w] at s
    have nc : 1-c ≠ 0 := by rw [show 1-c=a+b by linear_combination -w.total]; exact w.ab
    exact (mul_eq_zero.mp s).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ w.nc) nc) (pow_ne_zero _ (sub_ne_zero.mpr w.hc)))
  apply rankSystem u
  · exact aux u (z _ _ _ (by linear_combination c*u.total) u.nc)
  · apply aux u.rot
    have ne : a-1 ≠ 0 := by rw [show a-1= -(b+c) by linear_combination u.total]; exact neg_ne_zero.mpr u.bc
    have e := z (a-1) a a (by linear_combination a*u.total) ne
    rw [rotateNet u (by linear_combination a*u.total),mul_comm a b,mul_comm a c] at e
    exact e
  apply aux u.rot.rot
  have e := z b (b-1) b (by linear_combination b*u.total) u.nb
  rw [rotateNet u (by linear_combination b*u.total),
    rotateNet u.rot (by linear_combination b*u.total),mul_comm a c,mul_comm b c] at e
  exact e

theorem noCommon [CharZero K] (u : Mass a b c) (s : K) :
    ¬ ∀ l i k, (P a b c l i k).eval s = 0 := by
  intro h
  apply noBase (x := c) (y := c*s) (z := -(a+b*s)) u (by ring) (fun e => u.nc e.1)
  intro l i k
  simpa only [affine u,add_sub_cancel] using h (l-a*b) (i-a*c) (k-b*c)
#print axioms rank
#print axioms noCommon
end
end FixedMass
