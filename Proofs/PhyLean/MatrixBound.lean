import PhyLean.Stieltjes

open Finset
namespace PhyLean.InversePositive
noncomputable section
variable {n : ℕ} (S : InversePositive n) {w : Fin n → ℝ} {g d : ℝ}

def dev (w : Fin n → ℝ) (D : ℝ) := ∑ i, (w i - D * S.p i)^2 / w i
def deficit (w : Fin n → ℝ) (g : ℝ) := S.mass - g * ∑ i, S.p i ^ 2 / w i
def best (d : ℝ) := (d*S.mass) / (d*S.mass-1)

theorem deficit_nonneg (ex : S.Lower w g) : 0 ≤ S.deficit w g := by
  have h := ex S.p
  simp only [S.row, mul_one] at h
  exact sub_nonneg.mpr h

theorem expanded (hw : ∀ i, 0 < w i) {B D : ℝ}
    (total : ∑ i, w i = B) (scale : D * S.mass = B) :
    B + S.dev w D = D^2 * ∑ i, S.p i ^ 2 / w i := by
  have expansion (i : Fin n) : (w i - D * S.p i)^2 / w i =
      w i - 2*D * S.p i + D^2 * (S.p i ^ 2 / w i) := by
    have hwi := (hw i).ne'
    field_simp
    ring
  unfold mass at scale
  unfold dev
  simp_rw [expansion]
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    total, mul_assoc 2 D, scale]
  ring

theorem local_test (ex : S.Lower w g)
    (i : Fin n) (r : ℝ) :
    g * (∑ j, S.p j ^ 2 / w j) +
      2*r*(1-g*S.p i/w i) - (S.A i i-g/w i)*r^2 ≤ S.mass := by
  let p := S.p
  let v (j : Fin n) := p j - if j = i then r else 0
  have act (j : Fin n) : (∑ k, S.A j k * v k) = 1 - S.A j i * r := by
    unfold v
    simp_rw [mul_sub, mul_ite, mul_zero]
    rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _)]
    rw [show (∑ k, S.A j k * p k) = 1 from S.row j]
  have lhs (j : Fin n) : v j ^ 2 / w j = p j ^ 2 / w j +
      (if j = i then (r^2-2*r*p i)/w i else 0) := by
    unfold v
    split
    · subst j; ring
    · ring
  have rhs (j : Fin n) : v j * (∑ k, S.A j k * v k) = p j - r * (S.A i j * p j) +
      (if j = i then S.A i i*r^2-r else 0) := by
    rw [act, S.sym j i]
    unfold v
    split
    · subst j; ring
    · ring
  have h := ex v
  simp_rw [lhs, rhs] at h
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_add_distrib,
    sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq', if_pos (mem_univ _)] at h
  have hp : (∑ j, S.A i j * p j) = 1 := S.row i
  rw [hp] at h
  change g * (∑ j, p j ^ 2 / w j) + 2*r*(1-g*p i/w i) - (S.A i i-g/w i)*r^2 ≤ ∑ j, p j
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem coordinate (ex : S.Lower w g) (i : Fin n) :
    (1-g*S.p i/w i)^2 ≤ (S.A i i-g/w i)*S.deficit w g := by
  apply Deformed.Path.scalar (S.deficit_nonneg ex)
  intro t
  unfold deficit
  linarith only [S.local_test ex i t]

/-- Stronger weight-dependent estimate before dropping the finite-size term. -/
theorem aggregate (hw : ∀ i, 0 < w i) (ex : S.Lower w g)
    (h : ∀ i, S.A i i ≤ d) :
    (∑ i, w i) - g * S.mass ≤
      (d*(∑ i, w i) - ((n : ℝ)-1)*g) * S.deficit w g := by
  have term (i : Fin n) :
      w i - 2*g*S.p i + g^2*(S.p i ^ 2 / w i) ≤
        (d*w i - g) * S.deficit w g := by
    have hi := hw i
    calc
      _ = w i * (1 - g * S.p i / w i)^2 := by field_simp; ring
      _ ≤ w i * ((S.A i i-g/w i)*S.deficit w g) :=
        mul_le_mul_of_nonneg_left (S.coordinate ex i) hi.le
      _ = (S.A i i*w i-g)*S.deficit w g := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sub_le_sub (mul_le_mul_of_nonneg_right (h i) hi.le) le_rfl)
        (S.deficit_nonneg ex)
  have h := sum_le_sum (s := univ) fun i _ => term i
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
  unfold deficit mass at *
  linarith only [h]


theorem mass_scale (hn : 2 ≤ n) (h : ∀ i, S.A i i ≤ d) : 1 < d*S.mass := by
  have z : (n:ℝ) ≤ d*S.mass := by
    unfold mass
    rw [Finset.mul_sum]
    simpa using (sum_le_sum (s := univ) fun i _ =>
      (S.diag_bound i).trans (mul_le_mul_of_nonneg_right (h i) (S.pos i).le))
  exact lt_of_lt_of_le (by exact_mod_cast (show 1 < n by omega)) z

theorem remainder (hn : 2 ≤ n) (h : ∀ i, S.A i i ≤ d) (hw : ∀ i, 0 < w i)
    (ex : S.Lower w g) :
    let T := ∑ i, w i
    let D := T / S.mass
    D * ((n:ℝ)-1)*g*S.deficit w g ≤
      (d*S.mass-1)*(D*T - g*(T+S.best d*S.dev w D)) := by
  intro T D
  have hp : 0 < n := by omega
  have ht : 0 < T := sum_pos (fun i _ => hw i) ⟨⟨0,hp⟩,mem_univ _⟩
  have hd : 0 < D := div_pos ht (S.mass_pos hp)
  have hs : D * S.mass = T := div_mul_cancel₀ _ (S.mass_pos hp).ne'
  have eq : D^2 * S.deficit w g = D*T - g*(T + S.dev w D) := by
    rw [S.expanded hw (show ∑ i, w i = T from rfl) hs]
    unfold deficit
    rw [← hs]; ring
  have he : T - g * S.mass ≤ (d*T - ((n:ℝ)-1)*g) * S.deficit w g := S.aggregate hw ex h
  have hb : (d*S.mass-1)*S.best d = d*S.mass :=
    mul_div_cancel₀ _ (sub_pos.mpr (S.mass_scale hn h)).ne'
  have id : (d*S.mass-1)*(D*T - g*(T+S.best d*S.dev w D)) =
      D*(d*T*S.deficit w g-(T-g*S.mass)) := by
    rw [← hs] at eq ⊢
    linear_combination -(d*S.mass) * eq - g * S.dev w D * hb
  rw [id]
  linarith only [mul_le_mul_of_nonneg_left he hd.le]

theorem stability (hn : 2 ≤ n) (h : ∀ i, S.A i i ≤ d) (hw : ∀ i, 0 < w i) :
    let T := ∑ i, w i
    let D := T / S.mass
    S.gap w*(T+S.best d*S.dev w D) ≤ D*T := by
  intro T D
  have hp : 0 < n := by omega
  obtain ⟨hg,ex,_⟩ := S.gap_spec hp hw
  have ht : 0 < T := sum_pos (fun i _ => hw i) ⟨⟨0,hp⟩,mem_univ _⟩
  have hd : 0 < D := div_pos ht (S.mass_pos hp)
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have a := S.remainder hn h hw ex
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (le_trans (mul_nonneg (mul_pos (mul_pos hd (sub_pos.mpr hn')) hg).le
      (S.deficit_nonneg ex)) a) (sub_pos.mpr (S.mass_scale hn h)))

theorem dev_nonneg (hw : ∀ i, 0 < w i) (D : ℝ) : 0 ≤ S.dev w D :=
  sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le

theorem optimal (hn : 2 ≤ n) (hw : ∀ i, 0 < w i) :
    let T := ∑ i, w i
    let D := T / S.mass
    S.gap w ≤ D ∧ (S.gap w = D ↔ w = fun i => D*S.p i) := by
  intro T D
  have hp : 0 < n := by omega
  obtain ⟨hg,ex,ub⟩ := S.gap_spec hp hw
  have ht : 0 < T := sum_pos (fun i _ => hw i) ⟨⟨0,hp⟩,mem_univ _⟩
  have hs : D*S.mass = T := div_mul_cancel₀ _ (S.mass_pos hp).ne'
  have a : S.gap w*(T+S.dev w D) ≤ D*T := by
    rw [S.expanded hw (show ∑ i, w i = T from rfl) hs, ← hs]
    have b := sub_nonneg.mp (S.deficit_nonneg ex)
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg D)]
  have z := mul_nonneg hg.le (S.dev_nonneg hw D)
  have l : S.gap w ≤ D := le_of_mul_le_mul_right (by linarith only [a,z]) ht
  refine ⟨l, ?_, ?_⟩
  · intro e
    have v : S.dev w D ≤ 0 := nonpos_of_mul_nonpos_right
      (by rw [e] at a ⊢; linarith only [a]) hg
    funext i
    have b := single_le_sum (f := fun j => (w j-D*S.p j)^2/w j)
      (fun j _ => div_nonneg (sq_nonneg _) (hw j).le) (mem_univ i)
    have c := (div_le_iff₀ (hw i)).mp (b.trans v)
    nlinarith
  · intro e
    apply l.antisymm
    apply ub
    apply S.certify hw S.pos
    intro j
    rw [S.row, mul_one, e]

theorem equality_iff (hn : 2 ≤ n) (h : ∀ i, S.A i i ≤ d) (hw : ∀ i, 0 < w i) :
    let T := ∑ i, w i
    let D := T / S.mass
    S.gap w*(T+S.best d*S.dev w D) = D*T ↔ w = fun i => D*S.p i := by
  intro T D
  have hp : 0 < n := by omega
  obtain ⟨hg,ex,_⟩ := S.gap_spec hp hw
  have ht : 0 < T := sum_pos (fun i _ => hw i) ⟨⟨0,hp⟩,mem_univ _⟩
  have hd : 0 < D := div_pos ht (S.mass_pos hp)
  have opt := S.optimal hn hw
  constructor
  · intro eq
    have a := S.remainder hn h hw ex
    change D*((n:ℝ)-1)*S.gap w*S.deficit w (S.gap w) ≤
      (d*S.mass-1)*(D*T - S.gap w*(T+S.best d*S.dev w D)) at a
    rw [eq, sub_self, mul_zero] at a
    have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have b := mul_pos (mul_pos hd (sub_pos.mpr hn')) hg
    have f := (S.deficit_nonneg ex).antisymm (nonpos_of_mul_nonpos_right a b)
    have ag := S.aggregate hw ex h
    rw [← f, mul_zero] at ag
    exact opt.2.mp (opt.1.antisymm ((div_le_iff₀ (S.mass_pos hp)).mpr (sub_nonpos.mp ag)))
  · intro e
    have hx : S.dev w D = 0 := by rw [e]; simp [dev]
    have eg : S.gap w = D := opt.2.mpr e
    rw [hx, eg]; simp

end
end PhyLean.InversePositive

/-! Stieltjes specializations preserve the original interface. -/
namespace PhyLean.Stieltjes
noncomputable section
variable {n : ℕ} (S : Stieltjes n) {w : Fin n → ℝ} {g d : ℝ}

def dev (w : Fin n → ℝ) (D : ℝ) := ∑ i, (w i - D * S.p i)^2 / w i
def deficit (w : Fin n → ℝ) (g : ℝ) := S.mass - g * ∑ i, S.p i ^ 2 / w i
def best (d : ℝ) := (d*S.mass) / (d*S.mass-1)

theorem deficit_nonneg (ex : S.Lower w g) : 0 ≤ S.deficit w g :=
  S.toInversePositive.deficit_nonneg ex

theorem expanded (hw : ∀ i, 0 < w i) {B D : ℝ}
    (total : ∑ i, w i = B) (scale : D * S.mass = B) :
    B + S.dev w D = D^2 * ∑ i, S.p i ^ 2 / w i :=
  S.toInversePositive.expanded hw total scale

theorem local_test (ex : S.Lower w g)
    (i : Fin n) (r : ℝ) :
    g * (∑ j, S.p j ^ 2 / w j) +
      2*r*(1-g*S.p i/w i) - (S.A i i-g/w i)*r^2 ≤ S.mass :=
  S.toInversePositive.local_test ex i r

theorem coordinate (ex : S.Lower w g) (i : Fin n) :
    (1-g*S.p i/w i)^2 ≤ (S.A i i-g/w i)*S.deficit w g :=
  S.toInversePositive.coordinate ex i

theorem aggregate (hw : ∀ i, 0 < w i) (ex : S.Lower w g)
    (h : ∀ i, S.A i i ≤ d) :
    (∑ i, w i) - g * S.mass ≤
      (d*(∑ i, w i) - ((n : ℝ)-1)*g) * S.deficit w g :=
  S.toInversePositive.aggregate hw ex h

theorem mass_scale (hn : 2 ≤ n) (h : ∀ i, S.A i i ≤ d) : 1 < d*S.mass :=
  S.toInversePositive.mass_scale hn h

theorem remainder (hn : 2 ≤ n) (h : ∀ i, S.A i i ≤ d) (hw : ∀ i, 0 < w i)
    (ex : S.Lower w g) :
    let T := ∑ i, w i
    let D := T / S.mass
    D * ((n:ℝ)-1)*g*S.deficit w g ≤
      (d*S.mass-1)*(D*T - g*(T+S.best d*S.dev w D)) :=
  S.toInversePositive.remainder hn h hw ex

theorem stability (hn : 2 ≤ n) (h : ∀ i, S.A i i ≤ d) (hw : ∀ i, 0 < w i) :
    let T := ∑ i, w i
    let D := T / S.mass
    S.gap w*(T+S.best d*S.dev w D) ≤ D*T :=
  S.toInversePositive.stability hn h hw

theorem dev_nonneg (hw : ∀ i, 0 < w i) (D : ℝ) : 0 ≤ S.dev w D :=
  S.toInversePositive.dev_nonneg hw D

theorem optimal (hn : 2 ≤ n) (hw : ∀ i, 0 < w i) :
    let T := ∑ i, w i
    let D := T / S.mass
    S.gap w ≤ D ∧ (S.gap w = D ↔ w = fun i => D*S.p i) :=
  S.toInversePositive.optimal hn hw

theorem equality_iff (hn : 2 ≤ n) (h : ∀ i, S.A i i ≤ d) (hw : ∀ i, 0 < w i) :
    let T := ∑ i, w i
    let D := T / S.mass
    S.gap w*(T+S.best d*S.dev w D) = D*T ↔ w = fun i => D*S.p i :=
  S.toInversePositive.equality_iff hn h hw

end
end PhyLean.Stieltjes
