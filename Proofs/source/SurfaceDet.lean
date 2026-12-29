import ImplicitLift
import ArchDet
import Weights
open Polynomial Finset Matrix
namespace HeightDet
variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ}

def exponent (n m : ℕ) := n*m - m*(m+1)*(m+2)/6

theorem surfaceDet (m : ℕ) (P : Bi[X]) (x y z : I → ℤ) (s b : ℤ)
    (root : ∀ i, (P.map (atPair (p*x i) (p*y i))).eval (z i) = 0)
    (start : ∀ i, z i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((P.map (atPair (p*x i) (p*y i))).derivative.eval (z i) : ℤ) : ZMod p) = 1)
    (Q : I → Bi[X]) (A : Matrix I I ℤ)
    (ev : ∀ i j, A i j = ((Q i).map (atPair (p*x j) (p*y j))).eval (z j))
    (X : I → ℤ) (hx : ∀ i j, |A i j| ≤ X i)
    (small : (Nat.factorial (Fintype.card I) : ℤ) * (∏ i, X i) <
      (p:ℤ) ^ exponent (Fintype.card I) m) : A.det = 0 := by
  obtain ⟨U,hu⟩ := implicitLift m P x y z s b root start inv
  let w (k : Fin m × Fin m) := k.1.val + k.2.val
  let v (k : Fin m × Fin m) (j : I) := x j^k.2.val * y j^k.1.val
  let c (i : I) (k : Fin m × Fin m) := (((Q i).eval U).coeff k.1.val).coeff k.2.val
  have e : exponent (Fintype.card I) m =
      Fintype.card I * m - ∑ k, (m - w k) := by
    unfold exponent w
    have := surfaceLoss m
    omega
  rw [e] at small
  refine vanishing p m w v c A ?_ X hx small
  intro i j
  refine chain ?_ (expand ((Q i).eval U) p (x j) (y j) m)
  rw [ev,← eval_map_apply]
  apply dvd_trans (pow_dvd_pow _ (Nat.le_succ m))
  exact dvd_trans (Int.modEq_iff_dvd.mp (hu j).symm) (sub_dvd_eval_sub _ _ _)
end HeightDet
