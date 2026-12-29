import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import PhyLean.NegativeAttainment

/-! Algebraic candidates for the sharp coefficient. -/
open Matrix Finset Filter Topology
namespace PhyLean.Reversible
noncomputable section
variable {n : ℕ} (C : Reversible n)

def second (x : Fin n → ℝ) := C.mean fun i => x i ^ 2

theorem face_bound (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    C.negativePart * C.mean u ^ 2 ≤ C.cov u := by
  have m : 0 ≤ C.mean u := sum_nonneg fun i _ => mul_nonneg (C.positive i).le (hu i)
  rcases m.eq_or_lt with e|e
  · rw [cov,← e]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]
    exact sum_nonneg (s := univ) fun i _ => mul_nonneg (hu i) (sum_nonneg (s := univ) fun j _ =>
      mul_nonneg (mul_nonneg (C.positive i).le (C.nonneg i j)) (hu j))
  let v := (C.mean u)⁻¹ • u
  have hv (i) : 0 ≤ v i := mul_nonneg (inv_nonneg.mpr m) (hu i)
  have mv : C.mean v = 1 := by
    simp only [mean,v,Pi.smul_apply,smul_eq_mul,mul_left_comm (C.π _),← Finset.mul_sum]
    exact inv_mul_cancel₀ e.ne'
  let x := fun i => v i + (-1)
  have mx : C.mean x = 0 := by unfold x; rw [C.mean_shift,mv]; ring
  have hz : (x,1,v) ∈ C.feasible := by
    refine ⟨mx,zero_le_one,le_rfl,mv,fun i => ?_⟩
    change 0 ≤ v i ∧ 0 ≤ 1+1*x i ∧ (x i+1)^2 ≤ (1+1*x i)*v i
    unfold x
    exact ⟨hv i,by linarith [hv i],le_of_eq (by ring)⟩
  have l : C.negativePart ≤ C.moment x := C.minimum.2 (Set.mem_image_of_mem C.cost hz)
  have eq : C.cov x = C.cov v := C.cov_shift v (-1)
  rw [cov,mx,cov,mv] at eq
  refine (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans_eq ?_
  rw [show C.moment x = C.moment v - 1 by linarith,cov]
  unfold v moment
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  field_simp

theorem tangent_bound (x : Fin n → ℝ) :
    C.negativePart * C.second x ≤ C.moment x := by
  let y := fun i => x i - C.mean x
  have my : C.mean y = 0 := by
    simp only [mean,y,mul_sub,sum_sub_distrib,← Finset.sum_mul,C.total,one_mul,sub_self]
  have sy : C.second y = C.second x - C.mean x ^ 2 := by
    have a (i) : C.π i*y i^2 = C.π i*x i^2-C.π i*x i*(2*C.mean x)+C.π i*C.mean x^2 := by
      unfold y; ring
    unfold second mean
    simp_rw [a]
    rw [sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,C.total]
    unfold mean; ring
  have t : C.negativePart * C.second y ≤ C.moment y := by
    have nn : 0 ≤ C.second y := sum_nonneg (s := univ) fun i _ => mul_nonneg (C.positive i).le (sq_nonneg (y i))
    rcases nn.eq_or_lt with e|e
    · have l := C.moment_floor y
      change -C.second y ≤ _ at l
      rw [← e] at l ⊢
      linarith
    let s := Real.sqrt (C.second y)
    have hs : 0 < s := Real.sqrt_pos_of_pos e
    have eq : s^2 = C.second y := Real.sq_sqrt nn
    let z := s⁻¹ • y
    have mz : C.mean z = 0 := by
      simp only [mean,z,Pi.smul_apply,smul_eq_mul,mul_left_comm (C.π _),← Finset.mul_sum]
      change s⁻¹*C.mean y = 0
      rw [my,mul_zero]
    have sz : C.second z = 1 := by
      simp only [second,mean,z,Pi.smul_apply,smul_eq_mul,mul_pow,mul_left_comm (C.π _),
        ← Finset.mul_sum]
      change (s⁻¹)^2*C.second y = 1
      rw [inv_pow,eq,inv_mul_cancel₀ e.ne']
    have hz : (z,0,fun i => z i^2) ∈ C.feasible := by
      refine ⟨mz,le_rfl,zero_le_one,sz,fun i => ?_⟩
      simp [sq_nonneg]
    have l : C.negativePart ≤ C.moment z := C.minimum.2 (Set.mem_image_of_mem C.cost hz)
    refine (mul_le_mul_of_nonneg_right l nn).trans_eq ?_
    unfold z moment
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← eq]
    field_simp
  rw [sy,show C.moment y = C.cov x from C.centered_moment x,cov] at t
  linarith [mul_nonpos_of_nonpos_of_nonneg C.minimum_nonpos (sq_nonneg (C.mean x)),sq_nonneg (C.mean x)]

private def bump (x : Fin n → ℝ) (i : Fin n) (s : ℝ) (j : Fin n) :=
  x j + s*(if j = i then 1 else 0)

@[simp] private theorem bump_zero (x : Fin n → ℝ) (i : Fin n) : bump x i 0 = x := by
  ext; simp [bump]

private theorem db (x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun s => bump x i s j) (if j = i then (1:ℝ) else 0) 0 := by
  simpa [bump] using (hasDerivAt_const (0:ℝ) (x j)).fun_add
    ((hasDerivAt_id' (0:ℝ)).mul_const (if j = i then (1:ℝ) else 0))

private theorem dm (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s => C.mean (bump x i s)) (C.π i) 0 := by
  simpa [mean,mul_ite] using HasDerivAt.fun_sum (u := univ)
    (fun j _ => (db x i j).const_mul (C.π j))

private theorem ds (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s => C.second (bump x i s)) (2*C.π i*x i) 0 := by
  convert HasDerivAt.fun_sum (u := univ)
    (fun j _ => ((db x i j).fun_pow 2).const_mul (C.π j)) using 1 <;> try rfl
  simp [mul_ite]; ring

private theorem dq (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s => C.moment (bump x i s)) (2*(C.H *ᵥ x) i) 0 := by
  convert HasDerivAt.fun_sum (u := univ) (fun j _ => (db x i j).fun_mul
    (HasDerivAt.fun_sum (u := univ) (fun k _ => (db x i k).const_mul (C.H j k)))) using 1 <;> try rfl
  have b (j) : C.H j i = C.H i j := C.balance j i
  simp only [bump_zero,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,one_mul,
    sum_add_distrib,sum_ite_eq',mem_univ,if_true,mulVec,dotProduct]
  rw [two_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [b,mul_comm]

private theorem dh (x : Fin n → ℝ) (i : Fin n) (hx : ∀ j, 0 < x j) :
    HasDerivAt (fun s => C.harmonic (bump x i s)) (C.π i * C.harmonic x ^ 2 / x i ^ 2) 0 := by
  have dr : HasDerivAt (fun s => C.reciprocal (bump x i s)) (-C.π i / x i ^ 2) 0 := by
    convert HasDerivAt.fun_sum (u := univ) (fun j _ =>
      (hasDerivAt_const (0:ℝ) (C.π j)).fun_div (db x i j) (by simpa using (hx j).ne')) using 1 <;> try rfl
    rw [sum_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp
  convert (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div dr
    (by simpa using (C.reciprocal_pos hx).ne') using 1 <;> try rfl
  rw [bump_zero,harmonic]
  ring

def tangentRoots : Set ℝ := {c | ∃ x, 0 < C.second x ∧ C.moment x = c*C.second x ∧
  ∀ i, (C.H *ᵥ x) i = c*C.π i*x i}

def faceRoots : Set ℝ := {c | ∃ u, (∀ i, 0 ≤ u i) ∧ C.mean u = 1 ∧ C.cov u = c ∧
  ∀ i, 0 < u i → (C.H *ᵥ u) i = (1+c)*C.π i}

def critical (c : ℝ) (f : Fin n → ℝ) : Prop :=
  (∀ i, 0 < f i) ∧ C.loss f = 1 ∧ C.cov f = c ∧
  ∀ i, 2*(C.H *ᵥ f) i - 2*C.mean f*C.π i =
    c*(C.π i*(C.mean f-C.harmonic f) +
      C.mean f*(C.π i-C.π i*C.harmonic f^2/f i^2))

def roots : Set ℝ := C.tangentRoots ∪ C.faceRoots ∪ {c | ∃ f, C.critical c f}

theorem tangent_case {x : Fin n → ℝ} (he : C.moment x = C.negativePart)
    (le : C.second x ≤ 1) (hn : C.negativePart < 0) : C.negativePart ∈ C.tangentRoots := by
  have e : C.second x = 1 := by
    by_contra! b
    linarith only [C.tangent_bound x,he,mul_lt_mul_of_neg_left (lt_of_le_of_ne le b) hn]
  refine ⟨x,by linarith,by rw [e,mul_one,he],fun i => ?_⟩
  have l : IsLocalMin (fun s => C.moment (bump x i s) - C.negativePart*C.second (bump x i s)) 0 := by
    apply Eventually.of_forall
    intro s
    simp only [bump_zero,he,e,mul_one,sub_self]
    exact sub_nonneg.mpr (C.tangent_bound _)
  linarith only [l.hasDerivAt_eq_zero ((C.dq x i).fun_sub ((C.ds x i).const_mul C.negativePart))]

private theorem face_case {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (m : C.mean u = 1) (e : C.cov u = C.negativePart) : C.negativePart ∈ C.faceRoots := by
  refine ⟨u,hu,m,e,fun i hi => ?_⟩
  have l : IsLocalMin (fun s => C.moment (bump u i s) - (1+C.negativePart)*C.mean (bump u i s)^2) 0 := by
    have p : ∀ᶠ s in 𝓝 (0:ℝ), 0 < bump u i s i :=
      continuousAt_const.eventually_lt (db u i i).continuousAt (by simpa using hi)
    filter_upwards [p] with s hs
    have h (j) : 0 ≤ bump u i s j := by
      by_cases a : j = i
      · subst j; exact hs.le
      simpa [bump,a] using hu j
    have a := C.face_bound _ h
    unfold cov at a e
    simp only [bump_zero]
    rw [m] at e ⊢
    linarith
  have d := l.hasDerivAt_eq_zero ((C.dq u i).fun_sub (((C.dm u i).fun_pow 2).const_mul (1+C.negativePart)))
  norm_num [m] at d
  linarith

theorem critical_of_equal {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) (hl : C.loss f = 1)
    (eq : C.cov f = C.negativePart) : C.critical C.negativePart f := by
  refine ⟨hf,hl,eq,fun i => ?_⟩
  have l : IsLocalMin (fun s => C.cov (bump f i s) - C.negativePart*C.loss (bump f i s)) 0 := by
    have p : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, 0 < bump f i s j := eventually_all.mpr fun j =>
      continuousAt_const.eventually_lt (db f i j).continuousAt (by simpa using hf j)
    filter_upwards [p] with s hs
    simp only [bump_zero,eq,hl,mul_one,sub_self]
    exact sub_nonneg.mpr (C.minimum_valid _ hs)
  have d := l.hasDerivAt_eq_zero (((C.dq f i).fun_sub ((C.dm f i).fun_pow 2)).fun_sub
    (((C.dm f i).fun_mul ((C.dm f i).fun_sub (C.dh f i hf))).const_mul C.negativePart))
  norm_num at d
  linarith only [d]

theorem root_formula (h : ¬ C.H.PosSemidef) : IsLeast C.roots C.negativePart := by
  have hn := (C.negative_sharp h).1
  constructor
  · obtain ⟨⟨x,t,r⟩,hz,he⟩ := C.minimum.1
    change C.moment x = C.negativePart at he
    have z := hz
    change C.mean x = 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧ C.mean r = 1 ∧
      ∀ i, 0 ≤ r i ∧ 0 ≤ 1+t*x i ∧ (x i+t)^2 ≤ (1+t*x i)*r i at z
    obtain ⟨hm,ht,hu,hr,a⟩ := z
    rcases ht.eq_or_lt with et|et
    · subst t
      left; left
      apply C.tangent_case he _ hn
      rw [← hr]
      unfold second mean
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (by simpa using (a i).2.2) (C.positive i).le
    rcases hu.eq_or_lt with eu|eu
    · subst t
      left; right
      apply C.face_case (u := fun i => x i+1)
      · intro i; simpa [add_comm] using (a i).2.1
      · rw [C.mean_shift,hm,zero_add]
      rw [C.cov_shift,cov,hm,he]; ring
    right
    obtain ⟨f,hf,hl,e⟩ := C.interior_witness hz he et eu hn
    exact ⟨f,C.critical_of_equal hf hl e⟩
  · rintro c ((⟨x,hx,e,_⟩|⟨u,hu,m,e,_⟩)|⟨f,hf,hl,e,_⟩)
    · exact le_of_mul_le_mul_right ((C.tangent_bound x).trans_eq e) hx
    · simpa [m,e] using C.face_bound u hu
    · simpa [hl,e] using C.minimum_valid f hf

end
end PhyLean.Reversible
