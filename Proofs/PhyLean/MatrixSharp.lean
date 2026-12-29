import PhyLean.MatrixBound

/-! Extremizing allocations for inverse-positive SPD matrices. -/
open Finset
namespace PhyLean.InversePositive
noncomputable section
variable {n : ℕ} (S : InversePositive n) {B K L : ℝ}

def ValidAt (B K : ℝ) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (∑ i, w i) = B →
    S.gap w * (B + K*S.dev w (B/S.mass)) ≤ B/S.mass*B

/-- Handles the case of a decoupled coordinate as well. -/
theorem dominant (i : Fin n) (col : ∀ j, S.A j i ≤ S.A i i) (hL : 0 < L) :
    ∃ w : Fin n → ℝ, (∀ j, 0 < w j) ∧ S.Lower w 1 ∧ L < ∑ j, w j ∧
      S.mass - 1/S.A i i ≤ ∑ j, S.p j ^ 2 / w j := by
  let d := S.A i i
  have hd : 0 < d := S.pd.diag_pos
  have hp : 1/d ≤ S.p i := (div_le_iff₀ hd).mpr (by rw [mul_comm]; exact S.diag_bound i)
  rcases hp.eq_or_lt with e|e
  · let w (j : Fin n) := S.p j + if j = i then L else 0
    have hw (j : Fin n) : 0 < w j := add_pos_of_pos_of_nonneg (S.pos j)
      (by split <;> linarith)
    refine ⟨w,hw,S.certify hw S.pos ?_,?_,?_⟩
    · intro j
      rw [S.row, mul_one, one_mul]
      exact le_add_of_nonneg_right (by split <;> linarith)
    · apply lt_of_lt_of_le _ (single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ i))
      simp [w, S.pos i]
    · calc
        _ = ∑ j, (S.p j - if j = i then S.p i else 0) := by
          rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), ← e]; rfl
        _ ≤ _ := by
          apply sum_le_sum
          intro j _
          split
          · subst j; rw [sub_self]; exact div_nonneg (sq_nonneg _) (hw i).le
          · rename_i ne
            have hj := S.pos j
            simp [w,ne,sq, hj.ne']
  let δ := L / (d*L+d*(S.p i-1/d))
  have den : 0 < d*L+d*(S.p i-1/d) := add_pos (mul_pos hd hL) (mul_pos hd (sub_pos.mpr e))
  have ht : 0 < δ := div_pos hL den
  have eq : δ*(d*L+d*(S.p i-1/d)) = L := div_mul_cancel₀ _ den.ne'
  have lt : δ < 1/d := by
    unfold δ
    exact (div_lt_div_iff₀ den hd).mpr (by nlinarith [mul_pos hd (sub_pos.mpr e)])
  let u (j : Fin n) := S.p j - if i = j then δ else 0
  have hu (j : Fin n) : 0 < u j := by
    unfold u
    split
    · subst j; linarith
    · simpa using S.pos j
  let r (j : Fin n) := ∑ k, S.A j k * u k
  have act (j : Fin n) : r j = 1 - S.A j i * δ := by
    unfold r u
    simp_rw [mul_sub, mul_ite, mul_zero]
    rw [sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _), S.row]
  have hr (j : Fin n) : 0 < r j := by
    rw [act]
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right (col j) ht.le).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hd).mp lt))
  let v (j : Fin n) := u j / r j
  have hv (j : Fin n) : 0 < v j := div_pos (hu j) (hr j)
  have ev (j : Fin n) : v j * r j = u j := div_mul_cancel₀ _ (hr j).ne'
  refine ⟨v,hv,S.certify hv hu (fun j => by rw [one_mul]; exact (ev j).symm.le),?_,?_⟩
  · apply lt_of_lt_of_le _ (single_le_sum (f := v) (fun j _ => (hv j).le) (mem_univ i))
    apply (lt_div_iff₀ (hr i)).mpr
    rw [act, show S.A i i = d from rfl]
    unfold u
    rw [if_pos rfl]
    have z := mul_lt_mul_of_pos_right ((lt_div_iff₀ hd).mp lt) (sub_pos.mpr e)
    linarith only [eq, z, lt]
  · have hs : (∑ j, S.p j * r j) = S.mass - δ := by
      simp_rw [act, mul_sub, mul_one, ← mul_assoc]
      rw [sum_sub_distrib, ← Finset.sum_mul]
      have h : (∑ j, S.p j * S.A j i) = 1 := by
        rw [← S.row i]
        apply sum_congr rfl
        intro j _
        rw [S.sym j i, mul_comm]
      rw [h, one_mul]; rfl
    refine le_trans (b := ∑ j, S.p j * r j) (by rw [hs]; exact sub_le_sub le_rfl lt.le) ?_
    apply sum_le_sum
    intro j _
    apply (le_div_iff₀ (hv j)).mpr
    rw [mul_assoc, mul_comm (r j), ev, sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by split <;> linarith)) (S.pos j).le

/-- Normalize any gap-one lower certificate to a prescribed budget. -/
theorem transfer (hn : 0 < n) (hB : 0 < B) (hk : 0 < K) (valid : S.ValidAt B K)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ex : S.Lower w 1) :
    let T := ∑ i, w i
    T + K*S.dev w (T/S.mass) ≤ T/S.mass*T := by
  intro T
  have ht : 0 < T := sum_pos (fun i _ => hw i) ⟨⟨0,hn⟩,mem_univ _⟩
  let r := B/T
  have hr : 0 < r := div_pos hB ht
  have eq : r*T = B := div_mul_cancel₀ _ ht.ne'
  let v := fun i => r*w i
  have hv (i : Fin n) : 0 < v i := mul_pos hr (hw i)
  have ev : S.Lower v r := by
    intro x
    rw [Finset.mul_sum]
    have a := ex x
    rw [one_mul] at a
    refine le_trans (le_of_eq ?_) a
    apply sum_congr rfl
    intro i _
    unfold v
    field_simp
  have ge : r ≤ S.gap v := (S.gap_spec hn hv).2.2 ev
  have l := valid v hv (by unfold v; rw [← Finset.mul_sum]; exact eq)
  have m := (mul_le_mul_of_nonneg_right ge
    (add_nonneg hB.le (mul_nonneg hk.le (S.dev_nonneg hv (B/S.mass))))).trans l
  have e : B/S.mass = r*(T/S.mass) := by rw [← mul_div_assoc, eq]
  have a : S.dev v (r*(T/S.mass)) = r * S.dev w (T/S.mass) := by
    unfold dev v
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have hi := hw i
    field_simp
  rw [e,a,← eq] at m
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [m]

theorem maximal (hn : 2 ≤ n) (i : Fin n) (h : ∀ j, S.A j j ≤ S.A i i)
    (hB : 0 < B) (valid : S.ValidAt B K) : K ≤ S.best (S.A i i) := by
  by_contra! hK
  let d := S.A i i
  let M := S.mass
  have hd : 0 < d := S.pd.diag_pos
  have hm : 1 < d*M := S.mass_scale hn h
  have hp : 0 < M := S.mass_pos (by omega)
  have hk : 0 < K := lt_trans (div_pos (mul_pos hd hp) (sub_pos.mpr hm)) hK
  let z := K*(M-1/d)-M
  have hz : 0 < z := by
    have a := (div_lt_iff₀ (sub_pos.mpr hm)).mp hK
    unfold z
    field_simp
    linarith only [a]
  obtain ⟨v,hv,ex,large,T⟩ := S.dominant i (S.column i h) (div_pos (mul_pos hk (sq_pos_of_pos hp)) hz)
  let C := ∑ i, v i
  let D := C / M
  have hC : 0 < C := (div_pos (mul_pos hk (sq_pos_of_pos hp)) hz).trans large
  have hD : 0 < D := div_pos hC hp
  have scale : D * M = C := div_mul_cancel₀ _ hp.ne'
  have vx : C + K * S.dev v D ≤ D * C := S.transfer (by omega) hB hk valid hv ex
  have lo : D^2*(M-1/d) ≤ C + S.dev v D := by
    rw [S.expanded hv (show ∑ i, v i = C from rfl) scale]
    exact mul_le_mul_of_nonneg_left T (sq_nonneg D)
  have hzC : K*M^2 < C*z := (div_lt_iff₀ hz).mp large
  have hsmall : D*z ≤ (K-1)*M := by
    apply le_of_mul_le_mul_left _ hD
    rw [← scale] at vx lo
    unfold z
    linarith only [vx, mul_le_mul_of_nonneg_left lo hk.le]
  rw [← scale] at hzC
  nlinarith only [hzC, mul_le_mul_of_nonneg_left hsmall hp.le, sq_pos_of_pos hp]

def maxDiag (hn : 0 < n) := univ.sup' (show (univ : Finset (Fin n)).Nonempty from
  ⟨⟨0,hn⟩,mem_univ _⟩) (fun i => S.A i i)

/-- Exact best global coefficient for any positive budget. -/
theorem sharp (hn : 2 ≤ n) (hB : 0 < B) :
    IsGreatest {K | S.ValidAt B K} (S.best (S.maxDiag (by omega))) := by
  have hp : 0 < n := by omega
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => S.A i i)
    ⟨⟨0,hp⟩,mem_univ _⟩
  have h (j : Fin n) := hi j (mem_univ _)
  have e : S.maxDiag hp = S.A i i := by
    unfold maxDiag
    exact le_antisymm (sup'_le _ _ (fun j _ => h j)) (le_sup' (fun j => S.A j j) (mem_univ i))
  rw [e]
  refine ⟨?_, fun _ a => S.maximal hn i h hB a⟩
  intro w hw total
  subst B
  exact S.stability hn h hw

/-- A scalar has no allocation freedom. -/
theorem singleton (R : InversePositive 1) (B K : ℝ) : R.ValidAt B K := by
  intro w hw total
  let D := B/R.mass
  have hm := R.mass_pos (by decide)
  have eq : D*R.mass = B := div_mul_cancel₀ _ hm.ne'
  have e : ∀ i, w i = D*R.p i := by
    intro i
    fin_cases i
    simp only [mass, Fin.sum_univ_one] at eq total
    exact total.trans eq.symm
  have a := R.gap_spec (by decide) hw
  have l := sub_nonneg.mp (R.deficit_nonneg a.2.1)
  have hx : R.dev w D = 0 := by
    unfold dev
    simp_rw [e]
    simp
  have z : R.gap w * (B+R.dev w D) ≤ D*B := by
    rw [R.expanded hw total eq, ← eq]
    linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg D)]
  change R.gap w * (B+K*R.dev w D) ≤ D*B
  simpa [hx] using z

end
end PhyLean.InversePositive

/-! Stieltjes specializations preserve the original interface. -/
namespace PhyLean.Stieltjes
noncomputable section
variable {n : ℕ} (S : Stieltjes n) {B K L : ℝ}

def ValidAt (B K : ℝ) : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (∑ i, w i) = B →
    S.gap w * (B + K*S.dev w (B/S.mass)) ≤ B/S.mass*B

theorem dominant (i : Fin n) (hL : 0 < L) :
    ∃ w : Fin n → ℝ, (∀ j, 0 < w j) ∧ S.Lower w 1 ∧ L < ∑ j, w j ∧
      S.mass - 1/S.A i i ≤ ∑ j, S.p j ^ 2 / w j :=
  S.toInversePositive.dominant i (fun j => by
    by_cases e : j = i
    · subst j; exact le_rfl
    exact (S.off j i e).trans S.pd.diag_pos.le) hL

theorem transfer (hn : 0 < n) (hB : 0 < B) (hk : 0 < K) (valid : S.ValidAt B K)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (ex : S.Lower w 1) :
    let T := ∑ i, w i
    T + K*S.dev w (T/S.mass) ≤ T/S.mass*T :=
  S.toInversePositive.transfer hn hB hk valid hw ex

theorem maximal (hn : 2 ≤ n) (i : Fin n) (h : ∀ j, S.A j j ≤ S.A i i)
    (hB : 0 < B) (valid : S.ValidAt B K) : K ≤ S.best (S.A i i) :=
  S.toInversePositive.maximal hn i h hB valid

def maxDiag (hn : 0 < n) := univ.sup' (show (univ : Finset (Fin n)).Nonempty from
  ⟨⟨0,hn⟩,mem_univ _⟩) (fun i => S.A i i)

theorem sharp (hn : 2 ≤ n) (hB : 0 < B) :
    IsGreatest {K | S.ValidAt B K} (S.best (S.maxDiag (by omega))) :=
  S.toInversePositive.sharp hn hB

theorem singleton (R : Stieltjes 1) (B K : ℝ) : R.ValidAt B K :=
  R.toInversePositive.singleton B K

end
end PhyLean.Stieltjes
