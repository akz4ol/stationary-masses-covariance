import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
open Finset Polynomial
namespace HeightCount
noncomputable section
set_option maxHeartbeats 1600000

theorem delta (q : ℤ[X]) (a : ℤ) :
    ∃ r : ℤ[X], r.natDegree ≤ q.natDegree - 1 ∧
      ∀ i, (i-a) * eval i r = eval i q - eval a q := by
  refine ⟨q /ₘ (X-C a),by rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C],fun i => ?_⟩
  have e := modByMonic_add_div q (X-C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  have j := congrArg (eval i) e
  rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C] at j
  linarith

theorem exactSmall {u v P : ℤ} (h : u ≡ v [ZMOD P]) (e : |v-u| < P) : u = v := by
  by_contra ne
  have t := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne)))
    (show P ∣ |v-u| by rcases abs_choice (v-u) with t|t <;> rw [t] <;> simpa only [dvd_neg] using Int.modEq_iff_dvd.mp h)
  exact (not_le.mpr e) t

theorem recoverPoly (L M : ℕ) (N P Y : ℤ) (s : Finset ℤ) (y : ℤ → ℤ) (q : ℤ[X])
    (hn : 1 ≤ N) (hy : 0 < Y) (hs : s.card ≤ M)
    (gap : ∀ i ∈ s, ∀ j ∈ s, |i-j| ≤ N)
    (sz : ∀ i ∈ s, |y i| ≤ Y)
    (hd : q.natDegree ≤ L)
    (lift : ∀ i ∈ s, y i ≡ q.eval i [ZMOD P])
    (small : 2*Y * (2*N^M)^L < P) :
    ∃ r : ℚ[X], r.natDegree ≤ L ∧ ∀ i ∈ s, eval (i:ℚ) r = (y i : ℚ) := by
  induction L generalizing s Y y q with
  | zero =>
    by_cases e : s.Nonempty
    · obtain ⟨a,ha⟩ := e
      refine ⟨C (y a:ℚ),by simp,fun i hi => ?_⟩
      rw [eval_C]
      have u := lift a ha
      have v := lift i hi
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C] at u v
      have w : |y i-y a| ≤ 2*Y :=
        (abs_sub _ _).trans (by linarith [sz i hi,sz a ha])
      exact_mod_cast exactSmall (u.trans v.symm) (w.trans_lt (by simpa using small))
    · exact ⟨0,by simp,fun i hi => (e ⟨i,hi⟩).elim⟩
  | succ l ih =>
    by_cases e : s.Nonempty
    · obtain ⟨a,ha⟩ := e
      obtain ⟨r,dr,er⟩ := delta q a
      let t := s.erase a
      let d := ∏ i ∈ t, (i-a)
      let b := fun i => ∏ j ∈ t.erase i, (j-a)
      have nz : d ≠ 0 := prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (mem_erase.mp hi).1
      have fact (i) (hi : i ∈ t) : b i * (i-a) = d := prod_erase_mul _ _ hi
      let z := fun i => b i * (y i-y a)
      have nt : t.card ≤ M := (card_le_card (erase_subset a s)).trans hs
      have on (i) (hi : i ∈ t) : i ∈ s := (mem_erase.mp hi).2
      have zz (i) (hi : i ∈ t) : |z i| ≤ 2*N^M * Y := by
        have bb : |b i| ≤ N^M := by
          unfold b
          rw [abs_prod]
          apply (prod_le_prod (fun j _ => abs_nonneg (j-a))
            (fun j hj => gap j (on j (mem_erase.mp hj).2) a ha)).trans
          rw [prod_const]
          exact pow_le_pow_right₀ hn ((card_le_card (erase_subset i t)).trans nt)
        unfold z
        rw [abs_mul]
        have w : |y i-y a| ≤ 2*Y :=
          (abs_sub _ _).trans (by linarith [sz i (on i hi),sz a ha])
        exact (mul_le_mul bb w (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have cong (i) (hi : i ∈ t) : z i ≡ (C d*r).eval i [ZMOD P] := by
        rw [eval_mul,eval_C,← fact i hi,mul_assoc,er]
        exact ((lift i (on i hi)).sub (lift a ha)).mul_left _
      obtain ⟨u,du,eu⟩ := ih (2*N^M*Y) t z (C d*r) (by positivity) nt
        (fun i hi j hj => gap i (on i hi) j (on j hj)) zz
        ((natDegree_C_mul_le _ _).trans (by omega)) cong
        (by rw [pow_succ] at small; convert small using 1; ring)
      refine ⟨C (y a:ℚ) + C (d:ℚ)⁻¹ * ((X-C (a:ℚ))*u),?_,fun i hi => ?_⟩
      · refine natDegree_add_le _ _ |>.trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_))
        exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
      rw [eval_add,eval_C,eval_mul,eval_C,eval_mul,eval_sub,eval_X,eval_C]
      by_cases h : i = a
      · simp [h]
      have it := mem_erase.mpr ⟨h,hi⟩
      rw [eu i it]
      have hq : (d:ℚ) ≠ 0 := by exact_mod_cast nz
      have f : (b i:ℚ)*((i:ℚ)-a) = d := by exact_mod_cast fact i it
      unfold z
      push_cast
      field_simp
      rw [← f]
      ring
    · exact ⟨0,by simp,fun i hi => (e ⟨i,hi⟩).elim⟩
end
end HeightCount
