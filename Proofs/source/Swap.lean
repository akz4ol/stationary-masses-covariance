import Residue
import Mathlib.Tactic.NormNum.Prime
import Mathlib.GroupTheory.Perm.Support
open Polynomial
namespace PhyLean.Reversible.InteriorExample
noncomputable section
set_option maxHeartbeats 2000000
instance prime1277 : Fact (Nat.Prime 1277) := ⟨by norm_num⟩
variable {K : Type} [Field K] [CharP K 1277]

theorem fixedCount [DecidableEq K] :
    ((pattern K).roots.filter (fun x => x^1277 = x)).card = 5 := by
  have hd : quad K ≠ 0 := by
    exact (show (quad K).Monic by unfold quad; monicity!).ne_zero
  have h : (quad K).roots.filter (fun x => x^1277 = x) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨a,b⟩ := Multiset.mem_filter.mp hx
    exact moves x ((mem_roots hd).mp a) b
  have f (n : ℕ) : (n : K)^1277 = n := (map_natCast (frobenius K 1277) n)
  unfold pattern
  rw [roots_mul (by exact mul_ne_zero (by simp [X_sub_C_ne_zero]) hd)]
  simp only [roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _)),roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)),
    roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _)),roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C,Multiset.filter_add,h]
  have g (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K)^1277 = OfNat.ofNat n := f n
  simp [Multiset.filter_singleton,g]

theorem swap_of_pattern {ι : Type} [Fintype ι] [DecidableEq ι] (hc : Fintype.card ι = 7)
    (y : ι → K) (σ : Equiv.Perm ι) (hp : (∏ i, (X - C (y i))) = pattern K)
    (hf : ∀ i, y (σ i) = (y i)^1277) : σ.IsSwap := by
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
end PhyLean.Reversible.InteriorExample
