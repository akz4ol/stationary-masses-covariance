import Jet
open Polynomial TrivSqZeroExt
namespace Sectional
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra (T K) L]

def test (y : L) : (T K)[X] →+* TrivSqZeroExt L L :=
  eval₂RingHom (jet L) (inl y : TrivSqZeroExt L L)

theorem testFst (y : L) (h : (T K)[X]) : (test y h).fst = aeval y h := by
  have e : (fstHom L L L).toRingHom.comp (test (K := K) y) =
      (aeval y : (T K)[X] →ₐ[T K] L).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro x
      change (eval₂ (jet L) (inl y : TrivSqZeroExt L L) (C x)).fst = aeval y (C x)
      rw [eval₂_C,jetFst,aeval_C]
    · change (eval₂ (jet (K := K) L) (inl y : TrivSqZeroExt L L) X).fst = aeval y (X : (T K)[X])
      rw [eval₂_X,aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem testZero [CharZero K] {y : L} (hy : IsIntegral (T K) y)
    {h : (T K)[X]} (a : aeval y h = 0) (b : aeval y (derivative h) = 0) :
    test y h = 0 := by
  have m := minpoly.aeval (T K) y
  have nd := (minpoly.irreducible hy).separable.aeval_derivative_ne_zero m
  obtain ⟨g,rfl⟩ := minpoly.dvd (T K) y a
  rw [derivative_mul,map_add,map_mul,map_mul,m,zero_mul,add_zero] at b
  obtain ⟨f,rfl⟩ := minpoly.dvd (T K) y ((mul_eq_zero.mp b).resolve_left nd)
  rw [map_mul,map_mul,← mul_assoc]
  have z : (test y (minpoly (T K) y)).fst = 0 := (testFst _ _).trans m
  have sq : test y (minpoly (T K) y) * test y (minpoly (T K) y) = 0 := by
    apply TrivSqZeroExt.ext
    · rw [fst_mul,z,zero_mul]; rfl
    · rw [snd_mul,z]; simp
  rw [sq,zero_mul]
end
end Sectional
