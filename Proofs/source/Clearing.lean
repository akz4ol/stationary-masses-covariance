import Residues
import Values
open Polynomial GenericSeven
namespace HilbertLocal
noncomputable section
set_option maxHeartbeats 2000000

def localEq (x y : ℤ[X]) : Prop :=
  ∀ (K : Type) [Field K] (_ : (143 : K) = 0) (f : ℤ →+* K), x.map f = y.map f

def sat (x : ℚ[X]) (y : ℤ[X]) : Prop :=
  ∃ (d : ℤ) (n : ℤ[X]), d ≠ 0 ∧ localEq (C d) 1 ∧
    n.map (algebraMap ℤ ℚ) = C (d : ℚ) * x ∧ localEq n y

theorem sat.int (n : ℤ[X]) : sat (n.map (algebraMap ℤ ℚ)) n :=
  ⟨1,n,one_ne_zero,by intro K _ _ f; simp,by simp,by intro K _ _ f; rfl⟩

variable {x y : ℚ[X]} {a b : ℤ[X]}

theorem sat.add (u : sat x a) (v : sat y b) : sat (x+y) (a+b) := by
  obtain ⟨d,n,hd,dd,hn,en⟩ := u
  obtain ⟨e,m,he,ee,hm,em⟩ := v
  refine ⟨d*e,C e*n+C d*m,mul_ne_zero hd he,?_,?_,?_⟩
  · intro K _ h f
    rw [map_mul,Polynomial.map_mul,dd K h,ee K h,Polynomial.map_one,one_mul]
  · rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hn,hm,
      Polynomial.map_C,Polynomial.map_C,Int.cast_mul,map_mul]
    rw [show algebraMap ℤ ℚ e = (e : ℚ) by simp, show algebraMap ℤ ℚ d = (d : ℚ) by simp]
    ring
  · intro K _ h f
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,dd K h,ee K h,
      Polynomial.map_one,one_mul,one_mul,en K h,em K h,Polynomial.map_add]

theorem sat.mul (u : sat x a) (v : sat y b) : sat (x*y) (a*b) := by
  obtain ⟨d,n,hd,dd,hn,en⟩ := u
  obtain ⟨e,m,he,ee,hm,em⟩ := v
  refine ⟨d*e,n*m,mul_ne_zero hd he,?_,?_,?_⟩
  · intro K _ h f
    rw [map_mul,Polynomial.map_mul,dd K h,ee K h,Polynomial.map_one,one_mul]
  · rw [Polynomial.map_mul,hn,hm,Int.cast_mul,map_mul]
    ring
  · intro K _ h f
    rw [Polynomial.map_mul,en K h,em K h,Polynomial.map_mul]

abbrev A₀ := MvPolynomial (Fin 5) ℤ
def subst₀ {R : Type} [CommRing R] (u : Fin 5 → R) : A₀ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) u

theorem specializeAll {u : Fin 5 → ℚ} (h : ∀ i, sat (C (u i)) (C (base i)))
    (p : A₀[X]) : sat (p.map (subst₀ u)) (p.map (subst₀ base)) := by
  have aux (z : A₀) : sat (C (subst₀ u z)) (C (subst₀ base z)) := by
    induction z using MvPolynomial.induction_on with
    | C n => simpa [subst₀] using sat.int (C n)
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | mul_X a i ha =>
      rw [map_mul,map_mul,map_mul,map_mul]
      exact ha.mul (by simpa [subst₀] using h i)
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add,Polynomial.map_add]; exact ha.add hb
  | monomial i z =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C]
    exact (aux z).mul (by simpa using sat.int (X^i))

theorem liftChart {u : Fin 5 → ℚ} (h : ∀ i, sat (C (u i)) (C (base i))) :
    sat (chart u) (chart base) := by
  have e := specializeAll h (chart MvPolynomial.X)
  rw [maps,maps] at e
  simpa [Function.comp_def,subst₀] using e

theorem mapNum {R S : Type} [CommRing R] [CommRing S] (u : Fin 5 → R) (f : R →+* S) :
    (num u).map f = num (f ∘ u) := by
  simp only [num,Function.comp_apply,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_neg,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one]

theorem mapDen {R S : Type} [CommRing R] [CommRing S] (u : Fin 5 → R) (f : R →+* S) :
    (den u).map f = den (f ∘ u) := by
  simp only [den,Function.comp_apply,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_neg,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one]

theorem testsQ {u : Fin 5 → ℚ} (h : ∀ i, sat (C (u i)) (C (base i))) :
    eval 1 (num u) ≠ 0 ∧ eval 0 (den u) ≠ 0 := by
  have a := specializeAll h (num MvPolynomial.X)
  have b := specializeAll h (den MvPolynomial.X)
  rw [mapNum,mapNum] at a
  rw [mapDen,mapDen] at b
  simp [Function.comp_def,subst₀] at a b
  have hc : (143 : ZMod 11) = 0 := by decide
  constructor
  · obtain ⟨d,n,_,_,hn,e⟩ := a
    intro z
    have g := congrArg (eval 1) hn
    rw [eval_one_map,eval_mul,z,mul_zero] at g
    have v := congrArg (eval 1) (e (ZMod 11) hc (Int.castRingHom _))
    rw [eval_one_map,eval_one_map,(map_eq_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mp g,
      map_zero] at v
    norm_num [num,base,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] at v
    revert v
    decide
  · obtain ⟨d,n,_,_,hn,e⟩ := b
    intro z
    have g := congrArg (eval 0) hn
    rw [eval_zero_map,eval_mul,z,mul_zero] at g
    have v := congrArg (eval 0) (e (ZMod 11) hc (Int.castRingHom _))
    rw [eval_zero_map,eval_zero_map,(map_eq_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mp g,
      map_zero] at v
    norm_num [den,base,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four] at v
    revert v
    decide
end
end HilbertLocal
