import StationaryAuxiliary
open Polynomial Finset Matrix
namespace HeightDet
noncomputable section
variable {I : Type} {p : ℕ}
def line (F : Bi) (x : ℤ) := F.map (evalRingHom x)

theorem graph (m : ℕ) (F : Bi) (x y : I → ℤ) (s b : ℤ)
    (root : ∀ i, (line F (x i)).eval (y i) = 0)
    (start : ∀ i, y i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1) :
    ∃ Q : ℤ[X], ∀ i, y i ≡ Q.eval (x i) [ZMOD (p:ℤ)^(m+1)] := by
  induction m with
  | zero =>
    refine ⟨C s,fun i => ?_⟩
    rw [eval_C,pow_one]; exact start i
  | succ m ih =>
    obtain ⟨Q,h⟩ := ih
    refine ⟨Q - C b * F.eval Q,fun i => ?_⟩
    rw [eval_sub,eval_mul,eval_C]
    have e : eval (x i) (eval Q F) = eval (eval (x i) Q) (line F (x i)) :=
      (eval_map_apply (evalRingHom (x i)) Q).symm
    rw [e]
    exact HeightCount.better _ _ _ _ (root i) (h i) (inv i)

theorem along (Q : ℤ[X]) (r p x : ℤ) (m : ℕ) :
    p^m ∣ Q.eval (p*x+r) -
      ∑ i : Fin m, (p^i.val * ((taylor r Q).coeff i.val)) * x^i.val := by
  have e := truncateEval (RingHom.id ℤ) (taylor r Q) p x m
  simp only [RingHom.id_apply,eval₂_id,taylor_eval] at e
  convert e using 2
  congr 1
  funext i
  rw [mul_pow]
  ring

variable [Fintype I] [DecidableEq I]
def saving (n : ℕ) := n*n - n*(n+1)/2

theorem planeDet (F : Bi) (x y : I → ℤ) (r s b : ℤ)
    (root : ∀ i, (line F (x i)).eval (y i) = 0)
    (same : ∀ i, (p:ℤ) ∣ x i - r)
    (start : ∀ i, y i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1)
    (Q : I → Bi) (A : Matrix I I ℤ)
    (ev : ∀ i j, A i j = (line (Q i) (x j)).eval (y j))
    (X : I → ℤ) (hx : ∀ i j, |A i j| ≤ X i)
    (small : (Nat.factorial (Fintype.card I) : ℤ) * (∏ i, X i) <
      (p:ℤ) ^ saving (Fintype.card I)) : A.det = 0 := by
  let m := Fintype.card I
  obtain ⟨U,hu⟩ := graph m F x y s b root start inv
  choose t ht using same
  let v (k : Fin m) (j : I) := t j ^ k.val
  let c (i : I) (k : Fin m) := (taylor r ((Q i).eval U)).coeff k.val
  have e : saving m = m*m - ∑ k : Fin m, (m - k.val) := by
    unfold saving
    have := linearLoss m
    omega
  rw [e] at small
  refine vanishing p m Fin.val v c A ?_ X hx small
  intro i j
  refine chain ?_ (along ((Q i).eval U) r p (t j) m)
  rw [ev,← sub_eq_iff_eq_add.mp (ht j)]
  have h : eval (x j) (eval U (Q i)) = eval (eval (x j) U) (line (Q i) (x j)) :=
    (eval_map_apply (evalRingHom (x j)) U).symm
  rw [h]
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ m))
    (dvd_trans (Int.modEq_iff_dvd.mp (hu j).symm) (sub_dvd_eval_sub _ _ _))
end
end HeightDet
