import PhyLean.Gap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-! Qubit singlet projections on an arbitrary finite set of sites. -/
open scoped InnerProductSpace
namespace PhyLean.Spin
noncomputable section

abbrev Config (S : Type*) := S → Bool
abbrev State (S : Type*) [Fintype S] := EuclideanSpace ℂ (Config S)
variable {S : Type*} [DecidableEq S] [Fintype S]

def flip (a b : S) (s : Config S) : Config S := fun i => s (Equiv.swap a b i)

omit [Fintype S] in
@[simp] theorem flip_twice (a b : S) (s : Config S) : flip a b (flip a b s) = s := by
  funext i
  simp [flip]

def exchange (a b : S) : State S ≃ₗᵢ[ℂ] State S :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (⟨flip a b, flip a b, flip_twice a b, flip_twice a b⟩ : Equiv.Perm (Config S))

def bond (a b : S) : State S →ₗ[ℂ] State S :=
  (2 : ℂ)⁻¹ • (LinearMap.id - (exchange a b).toLinearEquiv.toLinearMap)

theorem at_config (a b : S) (x : State S) (s : Config S) :
    bond a b x s = (x s - x (flip a b s)) / 2 := by
  rw [div_eq_inv_mul]
  rfl

theorem bond_rev (a b : S) : bond b a = bond a b := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro s
  rw [at_config, at_config]
  rw [show flip b a s = flip a b s by funext i; simp only [flip, Equiv.swap_comm b a]]

theorem projection (a b : S) : Gap.Projection (bond a b) := by
  have inv (x : State S) : exchange a b (exchange a b x) = x := by
    apply PiLp.ext
    intro s
    change x (flip a b (flip a b s)) = x s
    rw [flip_twice]
  have act (x : State S) : bond a b x = (2 : ℂ)⁻¹ • (x - exchange a b x) := rfl
  constructor
  · intro x y
    have h := (exchange a b).inner_map_map x (exchange a b y)
    rw [inv] at h
    rw [act, act, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, h]
    simp [map_ofNat]
  · intro x
    simp only [act, map_smul, map_sub, inv]
    module

omit [Fintype S] in
theorem flip_comm {a b c d : S} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (s : Config S) : flip c d (flip a b s) = flip a b (flip c d s) := by
    funext i
    by_cases ia : i = a
    · simp [flip, ia, Equiv.swap_apply_def, ac, ad, bc, bd]
    by_cases ib : i = b
    · simp [flip, ib, Equiv.swap_apply_def, ac, ad, bc, bd]
    by_cases ic : i = c
    · simp [flip, ic, Equiv.swap_apply_def, ac.symm, bc.symm, ad.symm, bd.symm]
    by_cases id : i = d
    · simp [flip, id, Equiv.swap_apply_def, ac.symm, bc.symm, ad.symm, bd.symm]
    simp [flip, Equiv.swap_apply_def, ia, ib, ic, id]

theorem distant {a b c d : S} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (x : State S) : bond a b (bond c d x) = bond c d (bond a b x) := by
  apply PiLp.ext
  intro s
  simp only [at_config, flip_comm ac ad bc bd s]
  ring

omit [Fintype S] in
private theorem fixed {a b : S} {s : Config S} (h : s a = s b) : flip a b s = s := by
  funext i
  simp only [flip, Equiv.swap_apply_def]
  split_ifs <;> grind

theorem compression {a b c : S} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (x : State S) :
    bond a b (bond b c (bond a b x)) = (((1/2 : ℝ) ^ 2 : ℝ) : ℂ) • bond a b x := by
  apply PiLp.ext
  intro s
  have braid : flip a b (flip b c (flip a b s)) = flip b c (flip a b (flip b c s)) := by
    funext i
    simp only [flip, Equiv.swap_apply_def]
    split_ifs <;> grind
  simp only [PiLp.smul_apply, smul_eq_mul, at_config, flip_twice]
  norm_num
  by_cases h : s a = s b
  · rw [fixed h]
    ring
  by_cases k : s b = s c
  · rw [braid, fixed k]
    ring
  have e : s a = s c := by cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> grind
  have f : flip b c (flip a b s) = flip a b s := by
    apply fixed
    simp [flip, Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm, e]
  have g : flip a b (flip b c s) = flip b c s := by
    apply fixed
    simp [flip, Equiv.swap_apply_of_ne_of_ne ab ac, e]
  rw [f, g, flip_twice]
  ring

/-- The amplitude at a configuration reads the bit at a single site. -/
def readBit (a : S) : State S := WithLp.toLp 2 fun s : Config S => if s a then 1 else 0

theorem read_act (a b i : S) :
    bond a b (readBit i) = (2 : ℂ)⁻¹ • (readBit i - readBit (Equiv.swap a b i)) := by
  apply PiLp.ext
  intro s
  rw [at_config, div_eq_inv_mul]
  rfl

def uniform (S : Type*) [Fintype S] : State S := WithLp.toLp 2 fun _ => 1

omit [DecidableEq S] in
theorem uniform_ne : uniform S ≠ 0 := by
  intro h
  have he := congrArg (fun x : State S => x (fun _ => false)) h
  simp [uniform] at he

theorem uniform_ground (a b : S) : bond a b (uniform S) = 0 := by
  apply PiLp.ext
  intro s
  rw [at_config]
  simp [uniform]

end
end PhyLean.Spin
