import PhyLean.Exchange
import PhyLean.Chain

/-! Oriented rank-one bonds for the real positive deformation of a singlet. -/
open scoped InnerProductSpace ComplexConjugate
open PhyLean.Spin
namespace PhyLean.Deformed
noncomputable section

/-- The local ket is a|10⟩ - b|01⟩, with q = b/a. -/
structure Shape where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  unit : a^2 + b^2 = 1

variable (d : Shape)
def c : ℝ := d.a * d.b
theorem c_pos : 0 < c d := mul_pos d.ha d.hb
theorem c_le : c d ≤ 1/2 := by unfold c; nlinarith [d.unit, sq_nonneg (d.a-d.b)]

def ket (l r : Bool) : ℂ :=
  if l = r then 0 else if l then d.a else - (d.b : ℂ)

variable {S : Type*} [DecidableEq S] [Fintype S]

def bond (i j : S) : State S →ₗ[ℂ] State S where
  toFun x := WithLp.toLp 2 fun s : Config S =>
    ket d (s i) (s j) * (ket d (s i) (s j) * x s + ket d (s j) (s i) * x (flip i j s))
  map_add' x y := by
    apply PiLp.ext
    intro s
    simp
    ring
  map_smul' r x := by
    apply PiLp.ext
    intro s
    simp
    ring

theorem act (i j : S) (x : State S) (s : Config S) :
    bond d i j x s = ket d (s i) (s j) * (ket d (s i) (s j) * x s +
      ket d (s j) (s i) * x (flip i j s)) := rfl

omit [Fintype S] in
@[simp] theorem left (i j : S) (s : Config S) : flip i j s i = s j := by simp [Spin.flip]
omit [Fintype S] in
@[simp] theorem right (i j : S) (s : Config S) : flip i j s j = s i := by simp [Spin.flip]
omit [Fintype S] in
theorem other {k i j : S} (ki : k ≠ i) (kj : k ≠ j) (s : Config S) : flip i j s k = s k := by
  simp [Spin.flip, Equiv.swap_apply_of_ne_of_ne ki kj]

theorem hermitian (i j : S) (x y : State S) :
    ⟪bond d i j x, y⟫_ℂ = ⟪x, bond d i j y⟫_ℂ := by
  have real (l r : Bool) : conj (ket d l r) = ket d l r := by
    unfold ket
    split_ifs <;> simp
  let e : Equiv.Perm (Config S) := ⟨flip i j, flip i j, flip_twice i j, flip_twice i j⟩
  let f (s : Config S) := ket d (s i) (s j) * ket d (s j) (s i) * conj (x s) * y (flip i j s)
  have eq : ∑ s, f (flip i j s) = ∑ s, f s := Equiv.sum_comp e f
  let diag (s : Config S) := ket d (s i) (s j) ^ 2 * conj (x s) * y s
  calc
    _ = (∑ s, diag s) + ∑ s, f (flip i j s) := by
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      simp only [RCLike.inner_apply, act, map_mul, map_add, real, diag, f, left, right, flip_twice]
      ring
    _ = _ := by
      rw [eq, PiLp.inner_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      simp only [RCLike.inner_apply, act, diag, f]
      ring

theorem projection (i j : S) : Gap.Projection (bond d i j) := by
  refine ⟨hermitian d i j, fun x => ?_⟩
  have unit : (d.a : ℂ)^2 + (d.b : ℂ)^2 = 1 := by exact_mod_cast d.unit
  apply PiLp.ext
  intro s
  simp only [act, left, right, flip_twice]
  cases s i <;> cases s j <;> simp [ket] <;>
    left <;> first
      | linear_combination ((d.a : ℂ) * x s + - (d.b : ℂ) * x (flip i j s)) * unit
      | linear_combination (- (d.b : ℂ) * x s + d.a * x (flip i j s)) * unit

theorem compression {i j k : S} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (x : State S) :
    bond d i j (bond d j k (bond d i j x)) =
      (((c d)^2 : ℝ) : ℂ) • bond d i j x := by
  apply PiLp.ext
  intro s
  simp only [PiLp.smul_apply, smul_eq_mul, act, left, right, other ik.symm jk.symm,
    other ij ik, flip_twice, c, Complex.ofReal_pow, Complex.ofReal_mul]
  cases s i <;> cases s j <;> cases s k <;> simp [ket] <;> ring

theorem distant {i j k l : S} (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (x : State S) : bond d i j (bond d k l x) = bond d k l (bond d i j x) := by
  apply PiLp.ext
  intro s
  simp only [act, other ik il, other jk jl, other ik.symm jk.symm,
    other il.symm jl.symm, flip_comm ik il jk jl s]
  ring

def basis (r : Config S) : State S := WithLp.toLp 2 fun s : Config S => if s = r then 1 else 0

theorem basis_act (i j : S) (r : Config S) :
    bond d i j (basis r) = ket d (r i) (r j) •
      (ket d (r i) (r j) • basis r + ket d (r j) (r i) • basis (Spin.flip i j r)) := by
  apply PiLp.ext
  intro s
  rw [act]
  have hf : Spin.flip i j s = r ↔ s = Spin.flip i j r :=
    ⟨fun e => by rw [← e, flip_twice], fun e => by rw [e, flip_twice]⟩
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, basis, WithLp.ofLp_toLp, hf]
  by_cases h : s = r
  · subst s; rfl
  rw [if_neg h]
  by_cases h' : s = Spin.flip i j r
  · rw [if_pos h', h', left, right]; ring
  rw [if_neg h']; ring

def mark (i : S) : Config S := fun k => decide (k = i)
abbrev site (i : S) := basis (mark i)
def diff (i j : S) := (d.a : ℂ) • site i - (d.b : ℂ) • site j

omit [Fintype S] in
theorem flip_mark (i j : S) : Spin.flip i j (mark i) = mark j := by
  funext k
  simp only [Spin.flip, mark, Equiv.swap_apply_def]
  split_ifs <;> simp_all [eq_comm]

theorem site_left {i j : S} (h : i ≠ j) :
    bond d i j (site i) = (d.a : ℂ) • diff d i j := by
  unfold site diff
  rw [basis_act, flip_mark]
  simp [ket, mark, h.symm, site, sub_eq_add_neg]

theorem site_right {i j : S} (h : i ≠ j) :
    bond d i j (site j) = -(d.b : ℂ) • diff d i j := by
  have f : Spin.flip i j (mark j) = mark i := by rw [← flip_mark i j, flip_twice]
  unfold site diff
  rw [basis_act, f]
  simp [ket, mark, h, site, sub_eq_add_neg, add_comm]

theorem site_other {i j k : S} (ik : i ≠ k) (jk : j ≠ k) :
    bond d i j (site k) = 0 := by
  unfold site
  rw [basis_act]
  simp [mark, ket, ik, jk]

theorem diff_ne {i j : S} (h : i ≠ j) : diff d i j ≠ 0 := by
  intro e
  have ne : mark i ≠ mark j := fun eq => by
    have := congrFun eq i
    simp [mark, h] at this
  have := congrArg (fun x : State S => x (mark i)) e
  simp [diff, site, basis, ne, d.ha.ne'] at this

end
end PhyLean.Deformed
