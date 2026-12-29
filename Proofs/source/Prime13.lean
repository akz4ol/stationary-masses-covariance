import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime
import Mathlib.GroupTheory.Perm.Support
open Polynomial
namespace HilbertLocal
noncomputable section
set_option maxHeartbeats 3000000
instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
variable {K : Type} [Field K] [CharP K 13]
def quad (K : Type) [Field K] : K[X] := X^2 + 2
def pattern (K : Type) [Field K] : K[X] := (X - C (2 : K))*(X - C (3 : K))*(X - C (4 : K))*(X - C (10 : K))*(X - C (12 : K))*quad K
theorem simple : (pattern K).Separable := by
  have h : (13 : K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero K[X] 13
  refine ⟨((1) + (2)*X^1 + (7)*X^2 + (12)*X^3 + (2)*X^4 + (1)*X^5), ((5) + (12)*X^1 + (7)*X^2 + (6)*X^3 + (8)*X^4 + (3)*X^5 + (11)*X^6), ?_⟩
  have hd : derivative (pattern K) = ((7296) + (-12464)*X^1 + (13008)*X^2 + (-6952)*X^3 + (1730)*X^4 + (-186)*X^5 + (7)*X^6) := by
    simp only [pattern,quad,map_ofNat,derivative_mul,derivative_sub,derivative_add,
      derivative_X,derivative_ofNat,derivative_pow]
    norm_num [map_ofNat]
    ring
  rw [hd]
  simp only [pattern,quad,map_ofNat]
  linear_combination ((2363) + (1616)*X^1 + (-5032)*X^2 + (3976)*X^3 + (3016)*X^4 + (-5180)*X^5 + (11576)*X^6 + (-12353)*X^7 + (10754)*X^8 + (-5703)*X^9 + (1448)*X^10 + (-158)*X^11 + (6)*X^12)*h

theorem moves (x : K) (hx : eval x (quad K) = 0) : x^13 ≠ x := by
  have h : (13 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 13

  simp only [quad,eval_add,eval_pow,eval_X,eval_ofNat] at hx
  intro e
  have a : x^13 = 64*x := by
    rw [show (13:ℕ) = 2*6+1 by decide,pow_succ,pow_mul,show x^2 = -2 by linear_combination hx]
    ring
  rw [a] at e
  have b : x = 0 := by linear_combination 6*e - 29*x*h
  rw [b] at hx
  apply one_ne_zero (α := K)
  linear_combination 7*hx-h

theorem fixedCount [DecidableEq K] :
    ((pattern K).roots.filter (fun x => x^13 = x)).card = 5 := by
  have hd : quad K ≠ 0 := by
    exact (show (quad K).Monic by unfold quad; monicity!).ne_zero
  have h : (quad K).roots.filter (fun x => x^13 = x) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨a,b⟩ := Multiset.mem_filter.mp hx
    exact moves x ((mem_roots hd).mp a) b
  have f (n : ℕ) : (n : K)^13 = n := (map_natCast (frobenius K 13) n)
  unfold pattern
  rw [roots_mul (by exact mul_ne_zero (by simp [X_sub_C_ne_zero]) hd)]
  simp only [roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _)),roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)),
    roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _)),roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C,Multiset.filter_add,h]
  have g (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K)^13 = OfNat.ofNat n := f n
  simp [Multiset.filter_singleton,g]

theorem swap_of_pattern {ι : Type} [Fintype ι] [DecidableEq ι] (hc : Fintype.card ι = 7)
    (y : ι → K) (σ : Equiv.Perm ι) (hp : (∏ i, (X - C (y i))) = pattern K)
    (hf : ∀ i, y (σ i) = (y i)^13) : σ.IsSwap := by
  classical
  have inj : Function.Injective y := Separable.injective_of_prod_X_sub_C (hp.symm ▸ simple)
  have hr : (pattern K).roots = Finset.univ.val.map y := by
    rw [← hp,← roots_multiset_prod_X_sub_C (Finset.univ.val.map y),Multiset.map_map]
    rfl
  have t := fixedCount (K := K)
  rw [hr,Multiset.filter_map,Multiset.card_map,← Finset.filter_val] at t
  have hh : (Finset.univ.filter (fun i => σ i = i)).card = 5 := by
    simpa only [Finset.card,Function.comp_def,← hf,inj.eq_iff] using t
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => σ i = i)
  rw [hh,Finset.card_univ,hc] at e
  apply Equiv.Perm.card_support_eq_two.mp
  unfold Equiv.Perm.support
  exact Nat.add_left_cancel (n := 5) (e.trans (by decide : 7 = 5 + 2))
end
end HilbertLocal
