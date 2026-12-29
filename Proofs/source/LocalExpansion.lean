import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
open Polynomial Finset
namespace HeightDet
noncomputable section

theorem truncateEval {R : Type} [CommRing R] (f : R →+* ℤ)
    (P : R[X]) (p x : ℤ) (m : ℕ) :
    p^m ∣ P.eval₂ f (p*x) - ∑ i : Fin m, f (P.coeff i.val) * (p*x)^i.val := by
  rw [eval₂_eq_sum_range' f (n := m+(P.natDegree+1)) (by omega),
    sum_range_add,← Fin.sum_univ_eq_sum_range (fun i => f (P.coeff i) * (p*x)^i) m,
    add_sub_cancel_left]
  apply dvd_sum
  intro i _
  rw [mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

abbrev Bi := ℤ[X][X]
def atPair (x y : ℤ) : Bi →+* ℤ := eval₂RingHom (evalRingHom x) y

theorem chain {a b c t : ℤ} (h : t ∣ a - b) (g : t ∣ b - c) : t ∣ a - c :=
  sub_add_sub_cancel a b c ▸ dvd_add h g

theorem expand (P : Bi) (p x y : ℤ) (m : ℕ) :
    p^m ∣ atPair (p*x) (p*y) P -
      ∑ i : Fin m × Fin m, (p^(i.1.val+i.2.val) * ((P.coeff i.1.val).coeff i.2.val)) *
        (x^i.2.val * y^i.1.val) := by
  let f := evalRingHom (p*x)
  rw [Fintype.sum_prod_type]
  apply chain (truncateEval f P p y m)
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have t := truncateEval (RingHom.id ℤ) (P.coeff i.val) p x m
  have u := dvd_mul_of_dvd_left t ((p*y)^i.val)
  rw [sub_mul,sum_mul] at u
  simp only [RingHom.id_apply,eval₂_id] at u
  convert u using 2
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_add,mul_pow,mul_pow]
  ring
end
end HeightDet
