import StationaryAuxiliary
import Budget
open Polynomial Finset
namespace HeightDet
noncomputable section
variable {D : ℕ}

def feature (a b z : ℤ) (i : Rows D) : ℤ :=
  a^i.2.1.val * b^(i.1.val-i.2.1.val) * z^i.2.2.val

theorem bounded {a b z : ℤ} {H E : ℕ} (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hz : |z| ≤ (H:ℤ)^E) (pos : 1 ≤ H) (i : Rows D) :
    |feature a b z i| ≤ (H:ℤ)^cost E i := by
  have ij : i.2.1.val ≤ i.1.val := Nat.le_of_lt_succ i.2.1.isLt
  have ik : i.2.2.val ≤ 6 := Nat.le_of_lt_succ i.2.2.isLt
  rw [feature,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  calc
    _ ≤ (H:ℤ)^i.2.1.val * (H:ℤ)^(i.1.val-i.2.1.val) * ((H:ℤ)^E)^i.2.2.val := by gcongr
    _ = (H:ℤ)^(i.1.val + i.2.2.val*E) := by
      rw [← pow_add,Nat.add_sub_of_le ij,← pow_mul,mul_comm E,← pow_add]
    _ ≤ _ := by unfold cost; gcongr; exact_mod_cast pos

def featurePoly (r t : ℤ) (i : Rows D) : Bi[X] :=
  C (((C X : Bi) + (r : Bi))^i.2.1.val * (X + (t : Bi))^(i.1.val-i.2.1.val)) * X^i.2.2.val

theorem featureEval (x y z r t : ℤ) (i : Rows D) :
    (((featurePoly r t i).map (atPair x y)).eval z) = feature (x+r) (y+t) z i := by
  have a : atPair x y (C X) = x := by
    change eval₂ (evalRingHom x) y (C X) = x
    rw [eval₂_C]; exact eval_X
  have b : atPair x y X = y := eval₂_X _ _
  rw [featurePoly,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X]
  simp only [map_mul,map_pow,map_add,map_intCast,a,b,Int.cast_id,feature]

theorem localRelation {S : Type} [Fintype S] {p H E : ℕ} (P : Bi[X])
    (x y z : S → ℤ) (r t s b : ℤ)
    (root : ∀ i, (P.map (atPair (p*x i) (p*y i))).eval (z i) = 0)
    (start : ∀ i, z i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((P.map (atPair (p*x i) (p*y i))).derivative.eval (z i) : ℤ) : ZMod p) = 1)
    (hp : 1 < p) (h : H^7 ≤ p^18)
    (large : Nat.factorial (Fintype.card (Rows (cutoff E))) ≤ H)
    (bounds : ∀ i, |p*x i+r| ≤ H ∧ |p*y i+t| ≤ H ∧ |z i| ≤ (H:ℤ)^E) :
    ∃ c : Rows (cutoff E) → ℚ, c ≠ 0 ∧
      ∀ i, ∑ j, c j * (feature (p*x i+r) (p*y i+t) (z i) j : ℚ) = 0 := by
  have pos : 1 ≤ H := (Nat.factorial_pos _).trans_le large
  exact commonEquation (p := p) (order E) P x y z s b root start inv
    (featurePoly r t) (fun i => feature (p*x i+r) (p*y i+t) (z i))
    (fun j i => (featureEval _ _ _ _ _ j).symm) _
    (fun j i => bounded (bounds i).1 (bounds i).2.1 (bounds i).2.2 pos j)
    (affordable E hp h large)
end
end HeightDet
