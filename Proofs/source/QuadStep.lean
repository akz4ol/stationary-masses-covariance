import GramGlobal
import Mathlib.Data.Int.GCD
namespace NormCount
set_option maxHeartbeats 1800000

theorem generator (P : ℤ → Prop) (diff : ∀ x y : ℤ, P x → P y → P (x-y))
    (mul : ∀ x z : ℤ, P x → P (x*z)) (has : ∃ x, P x ∧ x ≠ 0) :
    ∃ r : ℤ, r ≠ 0 ∧ P r ∧ ∀ x, P x → r ∣ x := by
  classical
  obtain ⟨x,hx,nz⟩ := has
  have yes : ∃ j : ℕ, 0 < j ∧ P j := by
    refine ⟨x.natAbs,Int.natAbs_pos.mpr nz,?_⟩
    rw [Int.natCast_natAbs]
    rcases abs_choice x with e|e
    · rw [e]; exact hx
    rw [e]
    simpa using mul x (-1) hx
  let r : ℤ := Nat.find yes
  have pos : 0 < r := by unfold r; exact_mod_cast (Nat.find_spec yes).1
  have pr : P r := (Nat.find_spec yes).2
  refine ⟨r,pos.ne',pr,fun y hy => ?_⟩
  have d : P (y%r) := by rw [Int.emod_def]; exact diff y _ hy (mul _ _ pr)
  have a := Int.emod_nonneg y pos.ne'
  have b := Int.emod_lt_of_pos y pos
  apply Int.dvd_of_emod_eq_zero
  by_contra ne
  have m := Nat.find_min' yes (show 0 < (y%r).toNat ∧ P ((y%r).toNat : ℤ) from
    ⟨by omega,by rw [Int.toNat_of_nonneg a]; exact d⟩)
  have e : (Nat.find yes : ℤ) = r := rfl
  omega

def part (m t x : ℤ) := Int.gcd m (x-t)

theorem tagMul {m t x a b : ℤ} (h : m ∣ (x-t)*(a*(x+t)+b)) :
    m ∣ (part m t x : ℤ)*(a*(x+t)+b) := by
  rw [part,Int.gcd_eq_gcd_ab,add_mul]
  apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left h _

def stepFor (m g a b x r : ℤ) :=
  m ∣ g*a*r ∧ m ∣ r*(2*a*x+b)

theorem validStep {m t x y a b : ℤ}
    (hx : m ∣ (x-t)*(a*(x+t)+b)) (hy : m ∣ (y-t)*(a*(y+t)+b))
    (e : part m t x = part m t y) :
    stepFor m (part m t x) a b x (y-x) := by
  have v := tagMul hy
  rw [← e] at v
  have w := dvd_sub v (tagMul hx)
  have z : m ∣ (part m t x : ℤ)*a*(y-x) := by
    convert! w using 1
    ring
  have u : (part m t x : ℤ) ∣ x-t := Int.gcd_dvd_right _ _
  have s : (part m t x : ℤ) ∣ y-t := by rw [e]; exact Int.gcd_dvd_right _ _
  have r : (part m t x : ℤ) ∣ y-x := by simpa using dvd_sub s u
  obtain ⟨k,hk⟩ := u
  obtain ⟨l,hl⟩ := r
  refine ⟨z,?_⟩
  have j := dvd_add (dvd_mul_of_dvd_left (tagMul hx) l) (dvd_mul_of_dvd_left z k)
  convert! j using 1
  linear_combination -(part m t x : ℤ)*a*k*hl + (2*a*x+b)*hl + (part m t x : ℤ)*a*l*hk
end NormCount
