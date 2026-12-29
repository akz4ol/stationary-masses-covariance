import ProjectIntersection
open Polynomial Finset TraceSeven.Lattice
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2000000
theorem cubeCover (A B : ℕ) (h : 0 < B) :
    ∃ n : ℕ, A ≤ n ∧ 8*B ≤ n^3 ∧ n^3 ≤ (A^3+64)*B := by
  have e : ∃ m : ℕ, A ≤ m ∧ 8*B ≤ m^3 := by
    refine ⟨A+8*B,by omega,?_⟩
    exact (show 8*B ≤ A+8*B by omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  let n := Nat.find e
  obtain ⟨l,r⟩ := Nat.find_spec e
  refine ⟨n,l,r,?_⟩
  change A ≤ n at l
  change 8*B ≤ n^3 at r
  by_cases t : n ≤ A
  · exact (Nat.pow_le_pow_left t 3).trans ((Nat.le_add_right _ 64).trans
      (Nat.le_mul_of_pos_right _ h))
  have u : (n-1)^3 < 8*B := by
    by_contra! k
    exact Nat.find_min e (show n-1 < n by omega) ⟨by omega,k⟩
  by_cases j : n ≤ 1
  · have g := Nat.pow_le_pow_left j 3
    rw [add_mul]; omega
  calc
    n^3 ≤ (2*(n-1))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*(n-1)^3 := by ring
    _ ≤ 8*(8*B) := by omega
    _ ≤ _ := by rw [add_mul]; omega

def uniformCost := (factor 700 exponent)^3*((Nat.factorial 360)^3+64)
theorem chartCount {I : Type} {S : Finset I} {a b c : ℚ[X]} (h : Chart a b c)
    (x y z : I → ℤ) {B : ℕ} (pos : 0 < B)
    (inj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → z i = z j → i=j)
    (pr : ∀ i ∈ S, Primitive (x i) (y i) (z i))
    (pts : ∀ i ∈ S, Point a b c (x i) (y i) (z i))
    (hx : ∀ i ∈ S, |x i| ≤ 8*(B:ℤ)) (hy : ∀ i ∈ S, |y i| ≤ 8*(B:ℤ))
    (hz : ∀ i ∈ S, |z i| ≤ 8*(B:ℤ)) :
    S.card^3 ≤ uniformCost*B := by
  obtain ⟨n,l,r,t⟩ := cubeCover (Nat.factorial 360) B pos
  have m : 8*(B:ℤ) ≤ (n:ℤ)^3 := by exact_mod_cast r
  have k := fromSparse h.ha h.hb h.top.le pts (sparseChart h x y z inj pr pts) l
    (fun i hi => (hx i hi).trans m) (fun i hi => (hy i hi).trans m)
    (fun i hi => (hz i hi).trans m)
  apply (Nat.pow_le_pow_left k 3).trans
  rw [mul_pow,uniformCost,mul_assoc]
  exact Nat.mul_le_mul_left _ t
#print axioms chartCount
end
end TraceSeven.Projective
