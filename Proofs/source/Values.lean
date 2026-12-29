import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Polynomial
namespace GenericSeven
noncomputable section
set_option maxHeartbeats 2000000
def num {R : Type} [CommRing R] (u : Fin 5 → R) : R[X] :=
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
  let i := (y^2-z^2)*(b*c)
  let j := (z^2-x^2)*(a*c)
  let k := (x^2-y^2)*(a*b)
  v*(i*((a-l-m)*i+(l*j+m*k)) + (j*(l*i+((b-l-n)*j+n*k)) + k*(m*i+(n*j+(c-m-n)*k))))

def den {R : Type} [CommRing R] (u : Fin 5 → R) : R[X] :=
  let a := C (u 0)
  let b := C (u 1)
  let c := 1-a-b
  let x := c
  let y := c*X
  let z := -(a+b*X)
  (a*b*c)^2 * (x*(y^2-z^2)+(y*(z^2-x^2)+z*(x^2-y^2)))^2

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

theorem six (u : Fin 5 → R) : (num u).natDegree ≤ 6 ∧ (den u).natDegree ≤ 6 := by
  have k (i : Fin 5) : (C (u i)).natDegree ≤ 0 := by simp
  have one : (1 : R[X]).natDegree ≤ 0 := by simp
  have xx : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
  have a := k 0
  have b := k 1
  have c := minus (minus one a) b
  have y := times c xx
  have z := opp (plus a (times b xx))
  have v := plus (times a (power c 2)) (plus (times b (power y 2)) (times c (power z 2)))
  have i' := minus (power y 2) (power z 2)
  have j' := minus (power z 2) (power c 2)
  have k' := minus (power c 2) (power y 2)
  have i := times i' (times b c)
  have j := times j' (times a c)
  have q := times k' (times a b)
  have l := k 2
  have m := k 3
  have n := k 4
  have e := plus (times (minus (minus a l) m) i) (plus (times l j) (times m q))
  have f := plus (times l i) (plus (times (minus (minus b l) n) j) (times n q))
  have g := plus (times m i) (plus (times n j) (times (minus (minus c m) n) q))
  exact ⟨times v (plus (times i e) (plus (times j f) (times q g))),
    times (power (times (times a b) c) 2)
      (power (plus (times c i') (plus (times y j') (times z k'))) 2)⟩
end

theorem repeated {R : Type} [CommRing R] (u : Fin 5 → R) : eval 1 (den u) = 0 := by
  simp [den]
  ring

abbrev Params := MvPolynomial (Fin 5) ℚ
theorem tests : eval 1 (num (MvPolynomial.X : Fin 5 → Params)) ≠ 0 ∧
    eval 0 (den (MvPolynomial.X : Fin 5 → Params)) ≠ 0 := by
  let f : Params →+* ℚ := MvPolynomial.eval (fun i : Fin 5 => if i.val < 2 then 2 else 0)
  constructor <;> intro h <;> have a := congrArg f h <;>
    norm_num [num,den,f,Fin.val_ofNat] at a
end
end GenericSeven
