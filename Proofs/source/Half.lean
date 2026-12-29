import Family
open Polynomial GenericSeven
namespace HalfMass
noncomputable section
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] [CharZero K]

def branch (a b t : K) : Prop :=
  (a + b = 1/2 ∧ t = 1) ∨ ((a = 1/2 ∨ b = 1/2) ∧ t = -1)

private theorem secondFactor {a b t : K} (h : branch a b t) :
    let A := C a
    let B := C b
    let D := 1 - A - B
    let y := D * X
    let z := -(A+B*X)
    A*D^2+(B*y^2+D*z^2)+(D*y+D*z+y*z) =
      -A*B*D*(X-C t)^2 := by
  have ht : t^2 = 1 := by rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hh : 2*(1-a-b)-1=2*a*b*(t-1) := by
    rcases h with ⟨u,rfl⟩ | ⟨u|u,rfl⟩
    · linear_combination -2*u
    · rw [u]; ring
    · rw [u]; ring
  have ht' : C t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
  have hh' := congrArg (C : K →+* K[X]) hh
  simp only [map_sub,map_ofNat,map_one,map_mul] at hh'
  dsimp only
  linear_combination (1-C a-C b)*X*hh' + C a*C b*(1-C a-C b)*ht'

private theorem score {a b t : K} (h : branch a b t) :
    let A := C a
    let B := C b
    let D := 1 - A - B
    let y := D * X
    let z := -(A+B*X)
    let v := A*D^2+(B*y^2+D*z^2)
    (X-C t ∣ A*D^3+(B*y^3+D*z^3)) ∧ (X-C t ∣ v-D^2) ∧
      (X-C t ∣ v-y^2) ∧ (X-C t ∣ z^2-D^2) := by
  dsimp only
  simp only [dvd_iff_isRoot,IsRoot.def,eval_add,eval_sub,eval_mul,eval_neg,eval_pow,
    eval_X,eval_C,eval_one]
  rcases h with ⟨u,rfl⟩ | ⟨u|u,rfl⟩
  · rw [show b = 1/2-a by linear_combination u]
    exact ⟨by ring,by ring,by ring,by ring⟩
  all_goals rw [u]; exact ⟨by ring,by ring,by ring,by ring⟩

private theorem combine {R : Type} [CommRing R] {p x y z a b c e f g : R}
    (yx : p ∣ y^2 - x^2) (zx : p ∣ z^2 - x^2)
    (E : p^2 ∣ e) (F : p^2 ∣ f) (G : p^2 ∣ g) :
    p^3 ∣ a*(b*y^2*g-c*z^2*f)+b*(c*z^2*e-a*x^2*g)+c*(a*x^2*f-b*y^2*e) := by
  rw [show a*(b*y^2*g-c*z^2*f)+b*(c*z^2*e-a*x^2*g)+c*(a*x^2*f-b*y^2*e) =
    a*b*((y^2-x^2)*g) - a*c*((z^2-x^2)*f) + b*c*(((z^2-x^2)-(y^2-x^2))*e) by ring,
    show p^3 = p*p^2 by ring]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (mul_dvd_mul yx G) _)
    (dvd_mul_of_dvd_right (mul_dvd_mul zx F) _))
    (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_sub zx yx) E) _)

/-- The point of multiplicity at least three is 1 for a half-mass last state,
and -1 for either of the other two positions. -/
theorem cubic {u : Fin 5 → K} {t : K} (h : branch (u 0) (u 1) t) :
    (X-C t)^3 ∣ chart u := by
  let A := C (u 0)
  let B := C (u 1)
  let D := 1-A-B
  let y := D*X
  let z := -(A+B*X)
  let v := A*D^2+(B*y^2+D*z^2)
  let j := A*D^3+(B*y^3+D*z^3)
  let w := D*y+D*z+y*z
  let p := X-C t
  obtain ⟨hj,hx,hy,hz⟩ := score h
  have hw : p^2 ∣ v+w := by
    rw [show v+w = -A*B*D*p^2 from secondFactor h]
    exact dvd_mul_left _ _
  have aux (k q : K[X]) (hq : p ∣ v-q^2) :
      p^2 ∣ k*(j*(v-q^2)+2*v*(v+w)*q) := by
    apply dvd_mul_of_dvd_right
    apply dvd_add
    · rw [sq]; exact mul_dvd_mul hj hq
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw _) _
  have r := aux A D hx
  have s := aux B y hy
  have yx : p ∣ y^2-D^2 := by
    rw [show y^2-D^2 = (v-D^2)-(v-y^2) by ring]
    exact dvd_sub hx hy
  unfold chart
  apply combine yx hz
  · exact dvd_sub (dvd_mul_of_dvd_right s _) (dvd_mul_of_dvd_right r _)
  · exact dvd_sub (dvd_mul_of_dvd_right s _) (dvd_mul_of_dvd_right r _)
  · exact dvd_sub (dvd_mul_of_dvd_right s _) (dvd_mul_of_dvd_right r _)

theorem residual {u : Fin 5 → K} {t : K} (h : branch (u 0) (u 1) t)
    (nz : chart u ≠ 0) :
    ∃ q : K[X], chart u = (X-C t)^3*q ∧ q ≠ 0 ∧ q.natDegree ≤ 4 := by
  obtain ⟨q,e⟩ := cubic h
  have ne : q ≠ 0 := by intro z; apply nz; rw [e,z,mul_zero]
  refine ⟨q,e,ne,?_⟩
  have b := degreeBound u
  rw [e,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero t)) ne,natDegree_pow,
      natDegree_X_sub_C] at b
  omega
#print axioms cubic
#print axioms residual
end
end HalfMass
