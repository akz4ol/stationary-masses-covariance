import PhyLean.MatrixBound

open Finset
namespace PhyLean.InversePositive
noncomputable section
variable {n : ℕ} (S : InversePositive n) {w : Fin n → ℝ}

theorem design (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) :
    let D := B / S.mass
    let w := fun i => D*S.p i
    (∀ i, 0 < w i) ∧ (∑ i, w i) = B ∧ S.gap w = D := by
  intro D w
  have hp : 0 < n := by omega
  have hd : 0 < D := div_pos hB (S.mass_pos hp)
  have hw (i : Fin n) : 0 < w i := mul_pos hd (S.pos i)
  have eq : ∑ i, w i = B := by
    unfold w
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ (S.mass_pos hp).ne'
  refine ⟨hw,eq,?_⟩
  have h := (S.optimal hn hw).2
  rw [eq] at h
  exact h.mpr rfl

def normSq (w x : Fin n → ℝ) := ∑ i, x i ^ 2 / w i
def energy (x : Fin n → ℝ) := ∑ i, x i * ∑ j, S.A i j * x j

theorem normalize (hw : ∀ i, 0 < w i) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ y, normSq w y = 1 ∧ S.energy y * normSq w x = S.energy x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hp : 0 < normSq w x := sum_pos' (fun k _ => div_nonneg (sq_nonneg _) (hw k).le)
    ⟨j,mem_univ _,div_pos (sq_pos_of_ne_zero hj) (hw j)⟩
  let r := 1 / Real.sqrt (normSq w x)
  have hr : r^2 * normSq w x = 1 := by
    unfold r
    rw [div_pow, Real.sq_sqrt hp.le, one_pow, div_mul_cancel₀ _ hp.ne']
  refine ⟨fun i => r*x i, ?_, ?_⟩
  · rw [← hr]
    unfold normSq
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  · have eq : S.energy (fun i => r*x i) = r^2*S.energy x := by
      unfold energy
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      simp_rw [show ∀ j, S.A i j * (r*x j) = r*(S.A i j * x j) from fun j => by ring]
      rw [← Finset.mul_sum]; ring
    rw [eq, mul_right_comm, hr, one_mul]

theorem attained (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    ∃ x, normSq w x = 1 ∧ S.energy x = S.gap w := by
  let C := {x | normSq w x = 1}
  let b := fun i => Real.sqrt (w i)
  have hc : IsCompact C := by
    apply (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset
    · exact isClosed_eq (show Continuous (normSq w) by unfold normSq; fun_prop) continuous_const
    intro x hx
    have l (i : Fin n) : -b i ≤ x i ∧ x i ≤ b i := by
      have hi := single_le_sum (f := fun j => x j ^ 2 / w j)
        (fun j _ => div_nonneg (sq_nonneg _) (hw j).le) (mem_univ i)
      have z := (div_le_iff₀ (hw i)).mp (hi.trans_eq (show normSq w x = 1 from hx))
      apply abs_le.mp
      apply (Real.le_sqrt (abs_nonneg _) (hw i).le).mpr
      simpa using z
    exact ⟨fun i => (l i).1, fun i => (l i).2⟩
  have ne : S.p ≠ 0 := by
    intro e
    have h := S.pos ⟨0,hn⟩
    rw [e] at h
    exact lt_irrefl _ h
  obtain ⟨v,hv,_⟩ := S.normalize hw ne
  have ce : Continuous S.energy := by unfold energy; fun_prop
  obtain ⟨x,hx,m⟩ := hc.exists_isMinOn ⟨v,hv⟩ ce.continuousOn
  change normSq w x = 1 at hx
  obtain ⟨_,ex,ub⟩ := S.gap_spec hn hw
  refine ⟨x,hx,le_antisymm (ub ?_) ?_⟩
  · change S.Lower w _
    intro y
    by_cases e : y = 0
    · simp [e]
    obtain ⟨z,hz,eq⟩ := S.normalize hw e
    exact (mul_le_mul_of_nonneg_right (show S.energy x ≤ S.energy z from m hz)
      (show 0 ≤ normSq w y from sum_nonneg fun i _ =>
        div_nonneg (sq_nonneg _) (hw i).le)).trans_eq eq
  · have a : S.gap w * normSq w x ≤ S.energy x := (show S.Lower w _ from ex) x
    rwa [hx,mul_one] at a

/-- The Rayleigh minimum is the least generalized eigenvalue of
A x = g W⁻¹ x, including when the matrix is reducible. -/
def Eigen (w : Fin n → ℝ) (g : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, (∑ j, S.A i j * x j) = g*x i/w i

theorem least (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    IsLeast {g | S.Eigen w g} (S.gap w) := by
  have ex : S.Lower w (S.gap w) := (S.gap_spec hn hw).2.1
  constructor
  · obtain ⟨x,hx,eq⟩ := S.attained hn hw
    have ne : x ≠ 0 := by
      intro e
      simp [e,normSq] at hx
    refine ⟨x,ne,?_⟩
    intro i
    let r := fun k => ∑ j, S.A k j * x j
    have a : (r i - S.gap w*x i/w i)^2 ≤ (S.A i i-S.gap w/w i)*0 := by
      apply Deformed.Path.scalar le_rfl
      intro t
      let v := fun j => x j - if j = i then t else 0
      have act (j : Fin n) : (∑ k, S.A j k * v k) = r j - S.A j i * t := by
        unfold v r
        simp_rw [mul_sub, mul_ite, mul_zero]
        rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _)]
      have lhs (j : Fin n) : v j ^ 2 / w j = x j ^ 2 / w j +
          (if j = i then (t^2-2*t*x i)/w i else 0) := by
        unfold v
        split
        · subst j; ring
        · ring
      have rhs (j : Fin n) : v j * (∑ k, S.A j k * v k) = x j*r j - t * (S.A i j * x j) +
          (if j = i then S.A i i*t^2-t*r i else 0) := by
        rw [act, S.sym j i]
        unfold v
        split
        · subst j; ring
        · ring
      have z := ex v
      simp_rw [lhs,rhs] at z
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_add_distrib,
        sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq', if_pos (mem_univ _)] at z
      change (∑ j, x j ^ 2 / w j) = 1 at hx
      change (∑ j, x j*r j) = S.gap w at eq
      rw [hx,eq,show (∑ j, S.A i j*x j) = r i from rfl] at z
      simp only [div_eq_mul_inv] at z ⊢
      linarith only [z]
    rw [mul_zero] at a
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (a.antisymm (sq_nonneg _)))
  · rintro g ⟨x,ne,eq⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    have hp : 0 < ∑ i, x i ^ 2 / w i := sum_pos' (fun k _ => div_nonneg (sq_nonneg _) (hw k).le)
      ⟨j,mem_univ _,div_pos (sq_pos_of_ne_zero hj) (hw j)⟩
    apply le_of_mul_le_mul_right _ hp
    refine (ex x).trans_eq ?_
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [eq]; ring

end
end PhyLean.InversePositive

/-! Stieltjes specializations preserve the original interface. -/
namespace PhyLean.Stieltjes
noncomputable section
variable {n : ℕ} (S : Stieltjes n) {w : Fin n → ℝ}

theorem design (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) :
    let D := B / S.mass
    let w := fun i => D*S.p i
    (∀ i, 0 < w i) ∧ (∑ i, w i) = B ∧ S.gap w = D :=
  S.toInversePositive.design hn hB

def normSq (w x : Fin n → ℝ) := ∑ i, x i ^ 2 / w i
def energy (x : Fin n → ℝ) := ∑ i, x i * ∑ j, S.A i j * x j

theorem normalize (hw : ∀ i, 0 < w i) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ y, normSq w y = 1 ∧ S.energy y * normSq w x = S.energy x :=
  S.toInversePositive.normalize hw hx

theorem attained (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    ∃ x, normSq w x = 1 ∧ S.energy x = S.gap w :=
  S.toInversePositive.attained hn hw

def Eigen (w : Fin n → ℝ) (g : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, (∑ j, S.A i j * x j) = g*x i/w i

theorem least (hn : 0 < n) (hw : ∀ i, 0 < w i) :
    IsLeast {g | S.Eigen w g} (S.gap w) :=
  S.toInversePositive.least hn hw

end
end PhyLean.Stieltjes
