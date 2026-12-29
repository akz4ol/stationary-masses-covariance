import GramPlane
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Find
namespace NormCount
variable {I : Type} {p M : ℤ} {k : ℕ}

def level (p : ℤ) (k : ℕ) (x : ℤ) : Fin (k+1) :=
  ⟨Nat.findGreatest (fun t => p^t ∣ x) k, Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩

theorem move (hp : Prime p) {x y z : ℤ} (same : level p k x = level p k y)
    (h : p^k ∣ x*z) : p^k ∣ y*z := by
  let i := (level p k x).val
  have le : i ≤ k := Nat.le_of_lt_succ (level p k x).isLt
  have d (a : ℤ) : p^(level p k a).val ∣ a :=
    Nat.findGreatest_spec (P := fun t => p^t ∣ a) (Nat.zero_le k) (by simp)
  have dy : p^i ∣ y := by unfold i; rw [same]; exact d y
  by_cases e : i = k
  · rw [e] at dy; exact dvd_mul_of_dvd_left dy _
  have ne : ¬p^(i+1) ∣ x :=
    Nat.findGreatest_is_greatest (P := fun t => p^t ∣ x) (Nat.lt_succ_self i) (by omega)
  obtain ⟨a,ha⟩ := d x
  have eq : x = p^i*a := ha
  have na : ¬p ∣ a := fun r => ne (by rw [pow_succ,eq]; exact mul_dvd_mul_left _ r)
  have u : p^i * p^(k-i) = p^k := by rw [← pow_add,Nat.add_sub_of_le le]
  rw [eq,mul_assoc,← u,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h
  rw [← u]
  exact mul_dvd_mul dy (hp.pow_dvd_of_dvd_mul_left _ na h)

def Gram (g : I → I → ℤ) (M : ℤ) :=
  (∀ i, g i i = M) ∧ ∀ a b x y,
    (g a b ^ 2 - M*M)*g x y =
      g a b * (g a x * g b y + g a y * g b x) - M*g a x*g a y - M*g b x*g b y

theorem localClass (hp : Prime p) (g : I → I → ℤ) (h : Gram g M) (dv : p^k ∣ M) :
    ∃ f : I → Fin (k+1), ∀ x y, f x = f y → p^k ∣ 2*g x y := by
  induction k generalizing M g with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | succ k ih =>
    by_cases all : ∀ a b, p ∣ g a b
    · have d : p ∣ M := dvd_trans (dvd_pow_self _ (by omega : k+1 ≠ 0)) dv
      obtain ⟨m,hm⟩ := d
      choose q e using all
      have j : Gram q m := by
        constructor
        · intro i
          exact mul_left_cancel₀ hp.ne_zero ((e i i).symm.trans ((h.1 i).trans hm))
        intro a b x y
        have w := h.2 a b x y
        simp only [e,hm] at w
        apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
        linear_combination w
      rw [hm,pow_succ',mul_dvd_mul_iff_left hp.ne_zero] at dv
      obtain ⟨f,w⟩ := ih q j dv
      refine ⟨fun i => (f i).castSucc,fun x y r => ?_⟩
      rw [pow_succ',e,mul_left_comm]
      exact mul_dvd_mul_left _ (w x y (Fin.ext (congrArg (fun i : Fin (k+2) => i.val) r)))
    push Not at all
    obtain ⟨a,b,nz⟩ := all
    have cross (x y) : p^(k+1) ∣ g a b*g x y - (g a x*g b y + g a y*g b x) := by
      apply hp.pow_dvd_of_dvd_mul_left _ nz
      apply dv.trans
      refine ⟨M*g x y - g a x*g a y - g b x*g b y,?_⟩
      linear_combination h.2 a b x y
    have diag (x) : p^(k+1) ∣ g a x * (2*g b x) := by
      have w := cross x x
      rw [h.1] at w
      have t := dvd_sub (dvd_mul_of_dvd_right dv (g a b)) w
      rw [sub_sub_cancel] at t
      rw [show g a x * (2*g b x) = g a x * g b x + g a x * g b x by ring]
      exact t
    refine ⟨fun x => level p (k+1) (g a x),fun x y e => ?_⟩
    apply hp.pow_dvd_of_dvd_mul_left _ nz
    have r := dvd_add (move hp e.symm (diag y)) (move hp e (diag x))
    have s := dvd_add r (dvd_mul_of_dvd_right (cross x y) 2)
    convert s using 1
    ring
#print axioms localClass
end NormCount
