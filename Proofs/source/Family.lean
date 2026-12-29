import RigidityDegree
open Polynomial Matrix PhyLean PhyLean.Reversible
namespace GenericSeven
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def inputs (D : Reversible 3) : Fin 5 → ℝ :=
  ![D.π 0,D.π 1,D.H 0 1,D.H 0 2,D.H 1 2]

def chart {R : Type} [CommRing R] (u : Fin 5 → R) : R[X] :=
  let a := C (u 0)
  let b := C (u 1)
  let c := 1-a-b
  let l := C (u 2)
  let m := C (u 3)
  let n := C (u 4)
  let x := c
  let y := c*X
  let z := -(a+b*X)
  let v := a*x^2+(b*y^2+c*z^2)
  let j := a*x^3+(b*y^3+c*z^3)
  let t := x*y+x*z+y*z
  let r := a*(j*(v-x^2)+2*v*(v+t)*x)
  let s := b*(j*(v-y^2)+2*v*(v+t)*y)
  let e := (a-l-m)*s-l*r
  let f := l*s-(b-l-n)*r
  let g := m*s-n*r
  a*(b*y^2*g-c*z^2*f)+b*(c*z^2*e-a*x^2*g)+c*(a*x^2*f-b*y^2*e)

theorem maps {R T : Type} [CommRing R] [CommRing T] (u : Fin 5 → R) (f : R →+* T) :
    (chart u).map f = chart (f ∘ u) := by
  simp only [chart,Function.comp_apply,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_neg,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_ofNat]

section
variable {R : Type} [CommRing R] {f g : R[X]} {i j : ℕ}
private theorem plus (a : f.natDegree ≤ i) (b : g.natDegree ≤ j) :
    (f+g).natDegree ≤ max i j := (natDegree_add_le f g).trans (max_le_max a b)
private theorem minus (a : f.natDegree ≤ i) (b : g.natDegree ≤ j) :
    (f-g).natDegree ≤ max i j := (natDegree_sub_le f g).trans (max_le_max a b)
private theorem times (a : f.natDegree ≤ i) (b : g.natDegree ≤ j) :
    (f*g).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add a b)
private theorem power (a : f.natDegree ≤ i) (n : ℕ) :
    (f^n).natDegree ≤ n*i := (natDegree_pow_le).trans (Nat.mul_le_mul_left _ a)
private theorem opp (a : f.natDegree ≤ i) : (-f).natDegree ≤ i := by simpa using a

theorem degreeBound (u : Fin 5 → R) : (chart u).natDegree ≤ 7 := by
  have k (i : Fin 5) : (C (u i)).natDegree ≤ 0 := by simp
  have one : (1 : R[X]).natDegree ≤ 0 := by simp
  have two : (2 : R[X]).natDegree ≤ 0 := by simp
  have xx : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
  have a := k 0
  have b := k 1
  have c := minus (minus one a) b
  have y := times c xx
  have z := opp (plus a (times b xx))
  have v := plus (times a (power c 2)) (plus (times b (power y 2)) (times c (power z 2)))
  have j := plus (times a (power c 3)) (plus (times b (power y 3)) (times c (power z 3)))
  have t := plus (plus (times c y) (times c z)) (times y z)
  have w := times (times two v) (plus v t)
  have r := times a (plus (times j (minus v (power c 2))) (times w c))
  have s := times b (plus (times j (minus v (power y 2))) (times w y))
  have e := minus (times (minus (minus a (k 2)) (k 3)) s) (times (k 2) r)
  have f := minus (times (k 2) s) (times (minus (minus b (k 2)) (k 4)) r)
  have g := minus (times (k 3) s) (times (k 4) r)
  have A := times a (power c 2)
  have B := times b (power y 2)
  have D := times c (power z 2)
  exact plus (plus (times a (minus (times B g) (times D f)))
    (times b (minus (times D e) (times A g)))) (times c (minus (times A f) (times B e)))
end

theorem identity (D : Reversible 3) (t : ℝ) :
    eval t (chart (inputs D)) = (D.π 2)^7 * D.septic (D.direction 1 t) := by
  have ht := D.total
  have h0 := D.row 0
  have h1 := D.row 1
  simp [Fin.sum_univ_succ] at ht h0 h1
  have e : D.H 1 0 = D.H 0 1 := D.balance 1 0
  have a : 1-D.π 0-D.π 1 = D.π 2 := by linarith
  have b : D.π 0-D.H 0 1-D.H 0 2 = D.H 0 0 := by linarith
  have c : D.π 1-D.H 0 1-D.H 1 2 = D.H 1 1 := by linarith
  have d : D.π 2 * (-(D.π 0 + D.π 1*t)/D.π 2) = -(D.π 0 + D.π 1*t) :=
    mul_div_cancel₀ _ (D.positive 2).ne'
  rw [← septic_scale]
  have tri (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by simp [Fin.sum_univ_succ]
  have h : D.π 2 * D.direction 1 t 2 = -(D.π 0 + D.π 1*t) := by
    simpa [direction] using d
  simp only [chart,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_C,
    eval_neg,eval_ofNat,show inputs D 0 = D.π 0 from rfl,show inputs D 1 = D.π 1 from rfl,
    show inputs D 2 = D.H 0 1 from rfl,show inputs D 3 = D.H 0 2 from rfl,
    show inputs D 4 = D.H 1 2 from rfl,
    septic,det3,row5,rhs5,second,third,mean,pairTerms,tri,a,b,c,e,h,
    show D.direction 1 t 0 = 1 from rfl,show D.direction 1 t 1 = t from rfl,mul_one]


end
end GenericSeven
