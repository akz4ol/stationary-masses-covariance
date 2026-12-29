import Net
import Mathlib.Algebra.Polynomial.Reverse
open Polynomial GenericSeven
namespace FixedMass
noncomputable section
variable {K : Type} [Field K] {a b c : K}
set_option maxHeartbeats 1500000

theorem flip (a b c x y z l i k : K) : net a b c x y z l i k = net b a c y x z l k i := by
  have v : V b a c y x z = V a b c x y z := by unfold V; ring
  have j : J b a c y x z = J a b c x y z := by unfold J; ring
  have t : T y x z = T x y z := by unfold T; ring
  unfold net
  rw [v,j,t]
  dsimp only
  ring

theorem swapMass (u : Mass a b c) : Mass b a c := by
  refine ⟨by rw [← u.total]; ring,u.nb,u.na,u.nc,?_,?_,?_,u.hb,u.ha,u.hc⟩
  · rw [add_comm]; exact u.ab
  · rw [add_comm]; exact u.ca
  rw [add_comm]; exact u.bc

theorem reflectP [CharZero K] (u : Mass a b c) (l i k : K) :
    reflect 7 (P a b c l i k) = P b a c l k i := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply Polynomial.funext
  intro s
  rw [eval_mul,eval_mul,eval_X]
  by_cases z : s = 0
  · simp [z]
  congr 1
  let := invertibleOfNonzero (inv_ne_zero z)
  have e := eval₂_reflect_mul_pow (RingHom.id K) s⁻¹ 7 (P a b c l i k) (degreeBound _)
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id] at e
  rw [affine (swapMass u),flip,mul_comm b a]
  have nc := u.nc
  rw [scaled u l i k (by ring) (mul_ne_zero nc z),mul_div_cancel_left₀ _ nc,
    show c/(c*s) = s⁻¹ by field_simp]
  rw [← e]
  field_simp

theorem full [CharZero K] (u : Mass a b c) :
    ∃ l i k, (P a b c l i k).natDegree = 7 := by
  obtain ⟨l,i,k,e⟩ := not_forall.mp (noCommon (swapMass u) 0) |>.imp fun _ h =>
    not_forall.mp h |>.imp fun _ h' => not_forall.mp h'
  refine ⟨l,k,i,le_antisymm (degreeBound _) ?_⟩
  rw [← reflectP u,← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero] at e
  exact le_of_not_gt (fun h => e (coeff_eq_zero_of_natDegree_lt h))

#print axioms full
end
end FixedMass
