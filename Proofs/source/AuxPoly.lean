import SurfaceRelation
open Polynomial Finset
namespace HeightDet
noncomputable section
variable {D : ℕ}
abbrev Q2 := ℚ[X][X]
def atom (i : Rows D) (w : ℚ) : Q2[X] :=
  C (C (C w * X^i.2.1.val) * X^(i.1.val-i.2.1.val)) * X^i.2.2.val
def relation (c : Rows D → ℚ) := ∑ i, atom i (c i)

theorem key {i j : Rows D} (x : i.2.1.val = j.2.1.val)
    (y : i.1.val-i.2.1.val = j.1.val-j.2.1.val) (z : i.2.2.val = j.2.2.val) :
    i = j := by
  obtain ⟨a,b,c⟩ := i
  obtain ⟨d,e,f⟩ := j
  simp only at x y z
  have h : a = d := Fin.ext (by omega)
  subst d
  rw [Fin.ext x,Fin.ext z]

theorem recover (c : Rows D → ℚ) (i : Rows D) :
    (((relation c).coeff i.2.2.val).coeff (i.1.val-i.2.1.val)).coeff i.2.1.val = c i := by
  rw [relation,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff,sum_eq_single i]
  · simp only [atom,coeff_C_mul_X_pow,if_true]
  · intro j _ ne
    rw [atom,coeff_C_mul_X_pow]
    split
    · next z =>
        rw [coeff_C_mul_X_pow]
        split
        · next y =>
            rw [coeff_C_mul_X_pow,if_neg (fun x => ne (key x y z).symm)]
        · simp
    · simp
  · simp

theorem relNe {c : Rows D → ℚ} (h : c ≠ 0) : relation c ≠ 0 := by
  intro e
  apply h
  funext i
  rw [← recover c i,e]
  simp

theorem relDeg (c : Rows D → ℚ) : (relation c).natDegree ≤ 6 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
    (Nat.le_of_lt_succ i.2.2.isLt))

def ratPair (x y : ℤ) : Q2 →+* ℚ := eval₂RingHom (evalRingHom (x:ℚ)) (y:ℚ)

theorem relEval (c : Rows D → ℚ) (x y z : ℤ) :
    ((relation c).map (ratPair x y)).eval (z:ℚ) =
      ∑ i, c i * (feature x y z i : ℚ) := by
  rw [relation,Polynomial.map_sum,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [atom,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    eval_mul,eval_C,eval_pow,eval_X]
  have a (q : ℚ[X]) : ratPair x y (C q) = q.eval (x:ℚ) := eval₂_C _ _
  have b : ratPair x y X = (y:ℚ) := eval₂_X _ _
  rw [map_mul,a,map_pow,b,eval_mul,eval_C,eval_pow,eval_X,feature]
  push_cast
  ring
end
end HeightDet
