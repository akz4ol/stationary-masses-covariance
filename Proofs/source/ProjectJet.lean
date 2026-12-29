import PlaneLift
open Polynomial Finset Matrix HeightDet
namespace TraceSeven.Projective
noncomputable section
variable {I : Type} {p : ℕ}
theorem approxGraph (m : ℕ) (F : Bi) (x y : I → ℤ) (s b : ℤ)
    (root : ∀ i, (p:ℤ)^(m+1) ∣ (line F (x i)).eval (y i))
    (start : ∀ i, y i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1) :
    ∃ Q : ℤ[X], ∀ i, y i ≡ Q.eval (x i) [ZMOD (p:ℤ)^(m+1)] := by
  induction m with
  | zero =>
    refine ⟨C s,fun i => ?_⟩
    rw [eval_C,pow_one]; exact start i
  | succ m ih =>
    obtain ⟨Q,h⟩ := ih (fun i => dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (root i))
    refine ⟨Q - C b * F.eval Q,fun i => ?_⟩
    rw [eval_sub,eval_mul,eval_C]
    have e : eval (x i) (eval Q F) = eval (eval (x i) Q) (line F (x i)) :=
      (eval_map_apply (evalRingHom (x i)) Q).symm
    rw [e]
    let P := line F (x i)
    have a := HeightCount.better (P-C (P.eval (y i))) _ _ b
      (by rw [eval_sub,eval_C,sub_self]) (h i)
      (by rw [derivative_sub,derivative_C,sub_zero]; exact inv i)
    rw [eval_sub,eval_C] at a
    apply a.trans
    rw [Int.modEq_iff_dvd]
    convert dvd_mul_of_dvd_right (root i) (-b) using 1 <;> first | rfl | (unfold P; ring)

variable [Fintype I] [DecidableEq I]
theorem projectDet (F : Bi) (x y d : I → ℤ) (r s b : ℤ)
    (root : ∀ i, (p:ℤ)^(Fintype.card I + 1) ∣ (line F (x i)).eval (y i))
    (same : ∀ i, (p:ℤ) ∣ x i - r)
    (start : ∀ i, y i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((line F (x i)).derivative.eval (y i) : ℤ) : ZMod p) = 1)
    (Q : I → Bi) (A : Matrix I I ℤ)
    (ev : ∀ i j, (p:ℤ)^(Fintype.card I) ∣ A i j - (line (Q i) (x j)).eval (y j)*d j)
    (X : I → ℤ) (hx : ∀ i j, |A i j| ≤ X i)
    (small : (Nat.factorial (Fintype.card I) : ℤ) * (∏ i, X i) <
      (p:ℤ) ^ saving (Fintype.card I)) : A.det = 0 := by
  let m := Fintype.card I
  obtain ⟨U,hu⟩ := approxGraph m F x y s b root start inv
  choose t ht using same
  let v (k : Fin m) (j : I) := t j ^ k.val * d j
  let c (i : I) (k : Fin m) := (taylor r ((Q i).eval U)).coeff k.val
  have e : saving m = m*m - ∑ k : Fin m, (m - k.val) := by
    unfold saving
    have := linearLoss m
    omega
  rw [e] at small
  refine vanishing p m Fin.val v c A ?_ X hx small
  intro i j
  apply chain (ev i j)
  simp only [v,← mul_assoc,← sum_mul,← sub_mul]
  apply dvd_mul_of_dvd_left
  refine chain ?_ (along ((Q i).eval U) r p (t j) m)
  rw [← sub_eq_iff_eq_add.mp (ht j)]
  have h : eval (x j) (eval U (Q i)) = eval (eval (x j) U) (line (Q i) (x j)) :=
    (eval_map_apply (evalRingHom (x j)) U).symm
  rw [h]
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ m))
    (dvd_trans (Int.modEq_iff_dvd.mp (hu j).symm) (sub_dvd_eval_sub _ _ _))
#print axioms projectDet
end
end TraceSeven.Projective
