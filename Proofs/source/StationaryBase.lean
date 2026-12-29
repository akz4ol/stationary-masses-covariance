import Directions
open FixedMass

namespace StationaryBase
noncomputable section
variable {K : Type} [Field K]
set_option maxHeartbeats 1500000

structure Mass (a b c : K) : Prop where
  total : a+b+c=1
  na : a ≠ 0
  nb : b ≠ 0
  nc : c ≠ 0
  ab : a+b ≠ 0
  bc : b+c ≠ 0
  ca : c+a ≠ 0
variable {a b c x y z : K}
theorem Mass.rot (u : Mass a b c) : Mass b c a :=
  ⟨by rw [← u.total]; ring,u.nb,u.nc,u.na,u.bc,u.ca,u.ab⟩

theorem equalPair (u : Mass a b c) (hc : 2*c ≠ 1) (m : a*x+b*x+c*z=0) (h : ¬ (x=0 ∧ z=0)) :
    x^2 ≠ z^2 ∧ B (V a b c x x z) (J a b c x x z) (T x x z) x ≠ 0 := by
  have tot := u.total
  have l : x ≠ 0 := by
    intro e
    rw [e,mul_zero,mul_zero,zero_add,zero_add] at m
    exact h ⟨e,(mul_eq_zero.mp m).resolve_left u.nc⟩
  have r : z ≠ 0 := by
    intro e
    exact mul_ne_zero u.ab l (by rw [e,mul_zero,add_zero,← add_mul] at m; exact m)
  have minus : x-z ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e] at m
    exact l (by linear_combination m - x*tot)
  have plus : x+z ≠ 0 := by
    intro e
    exact mul_ne_zero (sub_ne_zero.mpr hc) l (by linear_combination -m + x*tot + c*e)
  have v : V a b c x x z = -x*z := by
    unfold V
    linear_combination (x+z)*m-x*z*tot
  have j : J a b c x x z = -x*z*(x+z) := by
    unfold J
    linear_combination (x^2+x*z+z^2)*m-x*z*(x+z)*tot
  constructor
  · exact sub_ne_zero.mp (by rw [show x^2-z^2=(x-z)*(x+z) by ring]; exact mul_ne_zero minus plus)
  · rw [v,j,B,T,show -x*z*(x+z)*(-x*z-x^2)+2*(-x*z)*(-x*z+(x*x+x*z+x*z))*x =
      -(x^2*z*(x+z)*(x-z)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ l) r) plus) minus)

theorem rotate (m : a*x+b*y+c*z=0) : b*y+c*z+a*x=0 := by
  rw [← m]; ring

theorem opp (u : Mass a b c) (xz : x ≠ z) (yz : y ≠ z)
    (h : V a b c x y z + T x y z = 0) (e : x+y=0) : False := by
  have tot := u.total
  apply mul_ne_zero (mul_ne_zero u.nc (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr yz)
  unfold V T at h
  linear_combination h - x^2*tot - (b*(y-x)+x+z-c*(x-z))*e

theorem distinct (u : Mass a b c) (m : a*x+b*y+c*z=0)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (jx : J a b c x y z = 0)
    (zero : V a b c x y z * (V a b c x y z + T x y z) = 0) : False := by
  rcases mul_eq_zero.mp zero with v|w
  · have l : x = 0 := by
      apply (mul_eq_zero.mp (show (a*(x-y)*(x-z))*x=0 from ?_)).resolve_left
        (mul_ne_zero (mul_ne_zero u.na (sub_ne_zero.mpr xy)) (sub_ne_zero.mpr xz))
      unfold V at v
      unfold J at jx
      linear_combination jx-(y+z)*v+y*z*m
    apply xy
    have r : y = 0 := by
      apply (mul_eq_zero.mp (show (b*(y-x)*(y-z))*y=0 from ?_)).resolve_left
        (mul_ne_zero (mul_ne_zero u.nb (sub_ne_zero.mpr xy.symm)) (sub_ne_zero.mpr yz))
      unfold V at v
      unfold J at jx
      linear_combination jx-(x+z)*v+x*z*m
    exact l.trans r.symm
  have p : (x+y)*(y+z)*(z+x) = 0 := by
    unfold V T at w
    unfold J at jx
    have tot := u.total
    linear_combination (x+y+z)*w-jx-(x*y+x*z+y*z)*m+x*y*z*tot
  rcases mul_eq_zero.mp p with h|h
  · rcases mul_eq_zero.mp h with e|e
    · exact opp u xz yz w e
    · apply opp u.rot xy.symm xz.symm _ e
      unfold V T at *
      linear_combination w
  apply opp u.rot.rot yz.symm xy _ h
  unfold V T at *
  linear_combination w

theorem notZero [CharZero K] (u : Mass a b c) 
    (hx : y=z → 2*a ≠ 1) (hy : x=z → 2*b ≠ 1) (hz : x=y → 2*c ≠ 1)
    (m : a*x+b*y+c*z=0)
    (n : ¬ (x=0 ∧ y=0 ∧ z=0)) :
    let v := V a b c x y z
    let j := J a b c x y z
    let t := T x y z
    ¬ (B v j t x=0 ∧ B v j t y=0 ∧ B v j t z=0) := by
  dsimp only
  rintro ⟨e,f,g⟩
  by_cases xy : x=y
  · subst y
    exact (equalPair u (hz rfl) m (by grind)).2 e
  by_cases yz : y=z
  · subst z
    apply (equalPair u.rot (hx rfl) (rotate m) (by grind)).2
    unfold V J T B at *
    linear_combination f
  by_cases xz : x=z
  · subst z
    apply (equalPair u.rot.rot (hy rfl) (rotate (rotate m)) (by grind)).2
    unfold V J T B at *
    linear_combination e
  let v := V a b c x y z
  let j := J a b c x y z
  let t := T x y z
  have e₁ : -j*(x+y)+2*v*(v+t) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
    change B v j t x=0 at e
    change B v j t y=0 at f
    unfold B at e f
    linear_combination e-f
  have e₂ : -j*(x+z)+2*v*(v+t) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xz)
    change B v j t x=0 at e
    change B v j t z=0 at g
    unfold B at e g
    linear_combination e-g
  have je : j = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr yz)
    linear_combination e₂-e₁
  apply distinct u m xy xz yz je
  change v*(v+t)=0
  rw [je] at e₁
  apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
  linear_combination e₁

theorem sqDiff (u : Mass a b c) 
    (hx : y=z → 2*a ≠ 1) (hy : x=z → 2*b ≠ 1) (hz : x=y → 2*c ≠ 1)
    (m : a*x+b*y+c*z=0) (n : ¬ (x=0 ∧ y=0 ∧ z=0))
    (xy : x^2=y^2) (yz : y^2=z^2) : False := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp xy with e|e
  · subst y
    exact (equalPair u (hz rfl) m (by grind)).1 yz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp yz with f|f
  · subst z
    exact (equalPair u.rot (hx rfl) (rotate m) (by grind)).1 xy.symm
  have l : x=z := by rw [e,f,neg_neg]
  subst z
  exact (equalPair u.rot.rot (hy rfl) (rotate (rotate m)) (by grind)).1 xy

private theorem force {r s P Q R : K} (ns : ¬ (r=0 ∧ s=0))
    (l : (r+s)*(Q-P)=0) (m : s*(R-P)=0) (n : r*(Q-R)=0) :
    P=Q ∧ Q=R := by
  simp only [mul_eq_zero,sub_eq_zero] at l m n
  grind

theorem noBase [CharZero K] (u : Mass a b c) 
    (hx : y=z → 2*a ≠ 1) (hy : x=z → 2*b ≠ 1) (hz : x=y → 2*c ≠ 1)
    (m : a*x+b*y+c*z=0)
    (n : ¬ (x=0 ∧ y=0 ∧ z=0)) :
    ¬ ∀ l i k, net a b c x y z l i k = 0 := by
  intro base
  let v := V a b c x y z
  let j := J a b c x y z
  let t := T x y z
  let r := a*B v j t x
  let s := b*B v j t y
  have ns : ¬ (r=0 ∧ s=0) := by
    rintro ⟨e,f⟩
    apply notZero u hx hy hz m n
    refine ⟨(mul_eq_zero.mp e).resolve_left u.na,(mul_eq_zero.mp f).resolve_left u.nb,?_⟩
    apply mul_left_cancel₀ u.nc
    change c*B v j t z = c*0
    have hv : a*x^2+(b*y^2+c*z^2) = v := rfl
    unfold r B at e
    unfold s B at f
    unfold B
    linear_combination v*j*u.total - j*hv + 2*v*(v+t)*m - e - f
  let P := b*c*(z^2-y^2)
  let Q := c*a*(x^2-z^2)
  let R := a*b*(y^2-x^2)
  have zero (l i k : K) :
      ((a-l-i)*s-l*r)*P + (l*s-(b-l-k)*r)*Q + (i*s-k*r)*R = 0 := by
    have h := base l i k
    unfold net at h
    dsimp only at h
    unfold P Q R r s v j t
    linear_combination h
  obtain ⟨eq,er⟩ := force (P := P) (Q := Q) (R := R) ns
    (by linear_combination zero 1 0 0 - zero 0 0 0)
    (by linear_combination zero 0 1 0 - zero 0 0 0)
    (by linear_combination zero 0 0 1 - zero 0 0 0)
  have zq : Q = 0 := by
    have k : a*P+b*Q+c*R=0 := by unfold P Q R; ring
    linear_combination k - a*eq + c*er - Q*u.total
  have zp := eq.trans zq
  have zr := er.symm.trans zq
  exact sqDiff u hx hy hz m n (sub_eq_zero.mp ((mul_eq_zero.mp zr).resolve_left (mul_ne_zero u.na u.nb))).symm
    (sub_eq_zero.mp ((mul_eq_zero.mp zp).resolve_left (mul_ne_zero u.nb u.nc))).symm
theorem support [CharZero K] (u : Mass a b c) (m : a*x+b*y+c*z=0)
    (n : ¬ (x=0 ∧ y=0 ∧ z=0)) :
    (∀ l i k, net a b c x y z l i k = 0) ↔
    (2*a=1 ∧ y=z ∧ x= -y) ∨ (2*b=1 ∧ x=z ∧ y= -x) ∨ (2*c=1 ∧ x=y ∧ z= -x) := by
  constructor
  · intro bad
    by_contra h
    apply noBase u _ _ _ m n bad
    · intro e f
      apply h
      exact Or.inl ⟨f,e,by linear_combination 2*m - 2*y*u.total - (x-y)*f + 2*c*e⟩
    · intro e f
      apply h
      exact Or.inr (Or.inl ⟨f,e,by linear_combination 2*m - 2*x*u.total - (y-x)*f + 2*c*e⟩)
    · intro e f
      apply h
      exact Or.inr (Or.inr ⟨f,e,by linear_combination 2*m - 2*x*u.total - (z-x)*f + 2*b*e⟩)
  · rintro (⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩) l i k <;>
      unfold net <;> dsimp only <;> ring
#print axioms support
end
end StationaryBase
