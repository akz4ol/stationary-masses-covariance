import Interp
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
open Polynomial Finset
namespace HeightCount
noncomputable section
set_option maxHeartbeats 1800000
def family {R : Type} [CommRing R] (n : ℕ) (a : ℕ → R[X]) (t : R) : R[X] :=
  ∑ i ∈ range (n+1), C ((a i).eval t) * X^i

def plug {R : Type} [CommRing R] (n : ℕ) (a : ℕ → R[X]) (Q : R[X]) :=
  ∑ i ∈ range (n+1), a i * Q^i

theorem plug_eval {R : Type} [CommRing R] (n : ℕ) (a : ℕ → R[X]) (Q : R[X]) (t : R) :
    eval t (plug n a Q) = eval (eval t Q) (family n a t) := by
  simp [plug,family,eval_finsetSum]

theorem plug_degree {R : Type} [CommRing R] {n D L : ℕ} {a : ℕ → R[X]}
    (h : ∀ i ≤ n, (a i).natDegree ≤ D) {Q : R[X]} (q : Q.natDegree ≤ L) :
    (plug n a Q).natDegree ≤ D+n*L := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have t := Nat.le_of_lt_succ (mem_range.mp hi)
  exact natDegree_mul_le.trans (Nat.add_le_add (h _ t)
    (natDegree_pow_le.trans (Nat.mul_le_mul t q)))

theorem family_map {R S : Type} [CommRing R] [CommRing S] (n : ℕ) (a : ℕ → R[X]) (t : R)
    (f : R →+* S) : (family n a t).map f = family n (fun i => (a i).map f) (f t) := by
  simp only [family,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,eval_map_apply]

theorem family_degree {R : Type} [CommRing R] (n : ℕ) (a : ℕ → R[X]) (t : R) :
    (family n a t).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le i).trans (Nat.le_of_lt_succ (mem_range.mp hi)))

def newDeg (n D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => D+(n+1)*newDeg n D j

theorem better {p : ℕ} {j : ℕ} (P : ℤ[X]) (y u b : ℤ)
    (root : P.eval y = 0) (h : y ≡ u [ZMOD (p:ℤ)^(j+1)])
    (inv : (b : ZMod p) * ((P.derivative.eval y : ℤ) : ZMod p) = 1) :
    y ≡ u - b*P.eval u [ZMOD (p:ℤ)^(j+1+1)] := by
  obtain ⟨w,e⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add y (u-y)
  rw [add_sub_cancel,root,add_zero] at e
  have t : (p:ℤ) ∣ 1 - b*P.derivative.eval y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [inv,sub_self]
  have a := Int.modEq_iff_dvd.mp h
  have r : (p:ℤ) ∣ u-y := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero j)) a
  rw [Int.modEq_iff_dvd,pow_succ _ (j+1),← e]
  have z := mul_dvd_mul a (dvd_sub t (dvd_mul_of_dvd_right r (b*w)))
  rwa [show u - b * (w * (u - y) ^ 2 + P.derivative.eval y * (u - y)) - y = (u-y)*((1-b*P.derivative.eval y)-b*w*(u-y)) by ring]

theorem liftMany {p : ℕ} [Fact p.Prime] {n D : ℕ} {a : ℕ → ℤ[X]}
    (h : ∀ i ≤ n, (a i).natDegree ≤ D) (j : ℕ) (r s : ZMod p)
    (ne : (family n (fun i => (a i).map (Int.castRingHom (ZMod p))) r).derivative.eval s ≠ 0) :
    ∃ q : ℤ[X], q.natDegree ≤ newDeg n D j ∧ ∀ t y : ℤ, (t : ZMod p) = r → (y : ZMod p) = s →
      (family n a t).eval y = 0 → y ≡ q.eval t [ZMOD (p:ℤ)^(j+1)] := by
  induction j with
  | zero =>
    refine ⟨C (s.val:ℤ),by rw [natDegree_C,newDeg],fun t y _ hy _ => ?_⟩
    rw [eval_C,pow_one,← ZMod.intCast_eq_intCast_iff]
    simpa using hy
  | succ j ih =>
    obtain ⟨q,d,hq⟩ := ih
    let z := (family n (fun i => (a i).map (Int.castRingHom (ZMod p))) r).derivative.eval s
    let b := (z⁻¹.val:ℤ)
    refine ⟨q-C b*plug n a q,?_,fun t y ht hy e => ?_⟩
    · have v := (natDegree_C_mul_le b _).trans (plug_degree h d)
      exact (natDegree_sub_le _ _).trans (max_le (by rw [newDeg,add_mul,one_mul]; omega)
        (v.trans (by rw [newDeg,add_mul,one_mul]; omega)))
    rw [eval_sub,eval_mul,eval_C,plug_eval]
    apply better _ _ _ _ e (hq t y ht hy e)
    have eq : (((family n a t).derivative.eval y : ℤ) : ZMod p) = z := by
      have w := eval_map_apply (Int.castRingHom (ZMod p)) (p := (family n a t).derivative) y
      rw [← derivative_map,family_map] at w
      simp [ht,hy,z] at w ⊢
      exact w.symm
    rw [eq]
    simpa [b] using inv_mul_cancel₀ (show z ≠ 0 from ne)
end
end HeightCount
