import PhyLean.Design

/-! Sharp stability at fixed length. The local Rayleigh tests control all
squared residuals using a common deficit. -/
open Finset
namespace PhyLean.Deformed.Path
noncomputable section

variable {n : ℕ} {d : Shape} {w : Fin n → ℝ} {g : ℝ}

def Valid (d : Shape) (n : ℕ) (K : ℝ) : Prop :=
  ∀ (w : Fin n → ℝ) (g : ℝ), (∀ i, 0 < w i) → Exact d w g →
    let B := ∑ i, w i
    let D := B / mass d n
    g * (B + K * deviation d w D) ≤ D * B

def best (d : Shape) (n : ℕ) := mass d n / (mass d n - 1)

def deficit (d : Shape) (w : Fin n → ℝ) (g : ℝ) :=
  mass d n - g * ∑ i, profile d n i ^ 2 / w i

theorem deficit_nonneg (hn : 0 < n) (hw : ∀ i, 0 < w i) (ex : Exact d w g) :
    0 ≤ deficit d w g := by
  have h := rayleigh hn hw ex (profile d n)
  simp only [profile_row, mul_one] at h
  exact sub_nonneg.mpr h

theorem scalar {x b F : ℝ} (hF : 0 ≤ F)
    (h : ∀ t : ℝ, 2*t*x - b*t^2 ≤ F) : x^2 ≤ b*F := by
  by_cases hb : 0 < b
  · have e := h (x/b)
    field_simp at e
    linarith only [e]
  have h0 : b = 0 := by
    by_contra ne
    have neg : b < 0 := lt_of_le_of_ne (le_of_not_gt hb) ne
    let t := (F+1)/(-b) + 1
    have ht : 1 ≤ t := by unfold t; linarith [div_nonneg (by linarith : 0 ≤ F+1) (neg_nonneg.mpr neg.le)]
    have he : -b * t = F+1-b := by unfold t; field_simp; ring
    have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ -b*t by linarith)
    nlinarith only [h t, h (-t), ht', he, neg]
  rw [h0, zero_mul]
  by_cases hx : x = 0
  · simp [hx]
  have e := h ((F+1)/x)
  rw [h0, zero_mul, mul_assoc, div_mul_cancel₀ _ hx] at e
  linarith

theorem coordinate (hn : 0 < n) (hw : ∀ i, 0 < w i) (ex : Exact d w g) (i : Fin n) :
    (1-g*profile d n i/w i)^2 ≤ (1-g/w i)*deficit d w g := by
  apply scalar (deficit_nonneg hn hw ex)
  intro t
  unfold deficit
  linarith only [local_test hn hw ex i t]

/-- Stronger weight-dependent estimate before dropping the finite-size term. -/
theorem aggregate (hn : 0 < n) (hw : ∀ i, 0 < w i) (ex : Exact d w g) :
    (∑ i, w i) - g * mass d n ≤
      ((∑ i, w i) - ((n : ℝ)-1)*g) * deficit d w g := by
  have term (i : Fin n) :
      w i - 2*g*profile d n i + g^2*(profile d n i ^ 2 / w i) ≤
        (w i - g) * deficit d w g := by
    have hi := hw i
    calc
      _ = w i * (1 - g * profile d n i / w i)^2 := by field_simp; ring
      _ ≤ w i * ((1-g/w i)*deficit d w g) :=
        mul_le_mul_of_nonneg_left (coordinate hn hw ex i) hi.le
      _ = _ := by field_simp
  have h := sum_le_sum (s := univ) fun i _ => term i
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
  unfold deficit mass at *
  linarith only [h]

theorem valid_of_mass (hm : 1 < mass d n) (hn : 0 < n) : Valid d n (best d n) := by
  intro w g hw ex B D
  have hp : 0 < B := sum_pos (fun i _ => hw i) ⟨⟨0,hn⟩,mem_univ _⟩
  have hd : 0 < D := div_pos hp (mass_pos d hn)
  have hs : D * mass d n = B := div_mul_cancel₀ _ (mass_pos d hn).ne'
  have h : B - g * mass d n ≤ B * deficit d w g := by
    refine (aggregate hn hw ex).trans (mul_le_mul_of_nonneg_right ?_ (deficit_nonneg hn hw ex))
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn : (1:ℝ) ≤ n)) ex.positive.le)
  have eq : D^2 * deficit d w g = D*B - g*(B + deviation d w D) := by
    rw [expanded hw (show ∑ i, w i = B from rfl) hs]
    unfold deficit
    rw [← hs]; ring
  have h' := mul_le_mul_of_nonneg_left h hd.le
  have h'' : D*B * deficit d w g = mass d n * (D*B - g*(B + deviation d w D)) := by
    rw [← eq, ← hs]; ring
  unfold best
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hm)
  rw [mul_assoc, add_mul, mul_right_comm (mass d n / _), div_mul_cancel₀ _ (sub_pos.mpr hm).ne']
  linarith only [h', h'', congrArg (fun z : ℝ => g*z) hs]

/-- The first site of the bond comparison matrix has a neighbor. -/
theorem first_gt_one (d : Shape) (hn : 2 ≤ n) :
    1 < profile d n ⟨0, by omega⟩ := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have ne : i ≠ j := by simp [i,j]
  have h : row d (profile d n) i <
      ∑ k, if i = k then profile d n i else 0 := by
    apply sum_lt_sum
    · intro k _
      by_cases he : i = k
      · subst k; simp [A]
      rw [if_neg he]
      exact mul_nonpos_of_nonpos_of_nonneg (off d i k he) (profile_pos d k).le
    · refine ⟨j, mem_univ _, ?_⟩
      rw [if_neg ne, A, if_neg ne, if_pos (Or.inl (show i.val+1 = j.val by rfl))]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (c_pos d)) (profile_pos d j)
  rw [profile_row, sum_ite_eq, if_pos (mem_univ _)] at h
  exact h

theorem mass_gt_one (d : Shape) (hn : 2 ≤ n) : 1 < mass d n :=
  (first_gt_one d hn).trans_le (single_le_sum
    (f := profile d n) (fun j _ => (profile_pos d j).le) (mem_univ _))

/-- A finite counterexample generator. Lower one profile coordinate by
δ in (0,1), then solve the equality rows for the weights, keeping gap one. -/
theorem dominant (d : Shape) (hn : 2 ≤ n) {L : ℝ} (hL : 0 < L) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ Exact d w 1 ∧ L < ∑ i, w i ∧
      mass d n - 1 ≤ ∑ i, profile d n i ^ 2 / w i := by
  let i : Fin n := ⟨0, by omega⟩
  let p := profile d n
  have hp : 1 < p i := first_gt_one d hn
  let δ := L / (L + (p i - 1))
  have den : 0 < L + (p i - 1) := by linarith
  have hδ : 0 < δ := div_pos hL den
  have lt : δ < 1 := (div_lt_one den).mpr (by linarith)
  let u (j : Fin n) := p j - if i = j then δ else 0
  have hu (j : Fin n) : 0 < u j := by
    unfold u
    split
    · subst j; linarith
    · simpa using profile_pos d j
  have act (j : Fin n) : row d u j = 1 - A d j i * δ := by
    unfold row u
    simp_rw [mul_sub, mul_ite, mul_zero]
    rw [sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)]
    rw [← row, show row d p j = 1 from profile_row d j]
  have hr (j : Fin n) : 0 < row d u j := by
    rw [act]
    by_cases he : j = i
    · subst j; simp [A, lt]
    linarith [mul_nonpos_of_nonpos_of_nonneg (off d j i he) hδ.le]
  let v (j : Fin n) := u j / row d u j
  have hv (j : Fin n) := div_pos (hu j) (hr j)
  have eq (j : Fin n) : 1 * u j = v j * row d u j := by
    rw [one_mul, show v j = u j / row d u j from rfl, div_mul_cancel₀ _ (hr j).ne']
  refine ⟨v, hv, exact_of_rows d (by omega) hv hu zero_lt_one eq, ?_, ?_⟩
  · apply lt_of_lt_of_le _ (single_le_sum (f := v) (fun j _ => (hv j).le) (mem_univ i))
    apply (lt_div_iff₀ (hr i)).mpr
    have e : δ * (L + (p i - 1)) = L := div_mul_cancel₀ _ den.ne'
    rw [act, show A d i i = 1 by simp [A]]
    unfold u
    rw [if_pos rfl]
    nlinarith [mul_pos (show 0 < p i by linarith) (sub_pos.mpr lt)]
  · have hsum : ∑ j, p j * row d u j = mass d n - δ := by
      simp_rw [act, mul_sub, mul_one, ← mul_assoc]
      rw [sum_sub_distrib, ← Finset.sum_mul]
      have h : ∑ j, p j * A d j i = 1 := by
        rw [← profile_row d i]
        apply sum_congr rfl
        intro j _
        rw [sym d j i, mul_comm]
      rw [h, one_mul]
      rfl
    refine le_trans (b := ∑ j, p j * row d u j) (by rw [hsum]; linarith) ?_
    apply sum_le_sum
    intro j _
    apply (le_div_iff₀ (hv j)).mpr
    change p j * row d u j * v j ≤ p j ^ 2
    rw [mul_assoc, mul_comm (row d u j), ← eq, one_mul, sq]
    apply mul_le_mul_of_nonneg_left _ (profile_pos d j).le
    exact sub_le_self _ (by split <;> linarith)

theorem maximal (hn : 2 ≤ n) {K : ℝ} (valid : Valid d n K) : K ≤ best d n := by
  by_contra! h
  let M := mass d n
  have hm : 1 < M := mass_gt_one d hn
  have hp : 0 < M := by linarith
  have hK : M < K*(M-1) := (div_lt_iff₀ (sub_pos.mpr hm)).mp h
  have hk : 0 < K := lt_trans (div_pos hp (sub_pos.mpr hm)) h
  let z := K*(M-1)-M
  have hz : 0 < z := sub_pos.mpr hK
  obtain ⟨v,hv,ex,large,T⟩ := dominant d hn (div_pos (mul_pos hk (sq_pos_of_pos hp)) hz)
  let B := ∑ i, v i
  let D := B / M
  have hB : 0 < B := (div_pos (mul_pos hk (sq_pos_of_pos hp)) hz).trans large
  have hD : 0 < D := div_pos hB hp
  have scale : D * M = B := div_mul_cancel₀ _ hp.ne'
  have vx : B + K * deviation d v D ≤ D * B := by simpa only [one_mul] using valid v 1 hv ex
  have lo : D^2*(M-1) ≤ B + deviation d v D := by
    rw [expanded hv (show ∑ i, v i = B from rfl) scale]
    exact mul_le_mul_of_nonneg_left T (sq_nonneg D)
  have hzB : K*M^2 < B*z := (div_lt_iff₀ hz).mp large
  have hsmall : D*z ≤ (K-1)*M := by
    apply le_of_mul_le_mul_left _ hD
    rw [← scale] at vx lo
    unfold z
    linarith only [vx, mul_le_mul_of_nonneg_left lo hk.le]
  rw [← scale] at hzB
  nlinarith only [hzB, mul_le_mul_of_nonneg_left hsmall hp.le, sq_pos_of_pos hp]

theorem sharp (d : Shape) (hn : 2 ≤ n) :
    Valid d n (best d n) ∧ ∀ K, Valid d n K → K ≤ best d n :=
  ⟨valid_of_mass (mass_gt_one d hn) (by omega), fun _ => maximal hn⟩

end
end PhyLean.Deformed.Path
