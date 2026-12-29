import PhyLean.NegativeCertificate
import PhyLean.NegativeRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The transposition with one fixed state admits a radical formula. -/
open Matrix Finset
namespace PhyLean.Reversible
noncomputable section

def swap (p : ℝ) (hp : 0 < p) (hr : 0 < 1-2*p) : Reversible 3 where
  π := ![p,p,1-2*p]
  P := !![0,1,0;1,0,0;0,0,1]
  positive := by intro i; fin_cases i <;> simp [hp,hr]
  total := by simp [Fin.sum_univ_succ]; ring
  nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  stochastic := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]
  balance := by intro i j; fin_cases i <;> fin_cases j <;> norm_num

variable {p : ℝ} (hp : 0 < p) (hr : 0 < 1-2*p)

theorem swap_low : (swap p hp hr).negativePart < -1 := by
  let C := swap p hp hr
  let f : Fin 3 → ℝ := ![1/2,4,1]
  have hf (i) : 0 < f i := by fin_cases i <;> norm_num [f]
  have l := C.minimum_valid f hf
  have a : C.moment f * C.reciprocal f < C.mean f := by
    norm_num [C,moment,reciprocal,mean,f,H,swap,dotProduct,mulVec,Fin.sum_univ_succ]
    linarith only [mul_pos hp hr]
  have e : C.moment f < C.mean f*C.harmonic f := by
    rw [harmonic,← mul_div_assoc,mul_one,lt_div_iff₀ (C.reciprocal_pos hf)]
    exact a
  change C.negativePart < -1
  by_contra! bad
  have b := (mul_le_mul_of_nonneg_right bad (C.loss_nonneg hf)).trans l
  unfold loss cov at b
  linarith

def swapM (p b : ℝ) := 1+p*(b+b^2-2)
def swapD (p b : ℝ) := 1+p*(b-1)
def swapValue (p b : ℝ) := -2*b*swapD p b^2/((1+b)*swapM p b)

private theorem coefficients {x y A B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hb : 0 < B) (a : y*x^2 = A*x^2+B) (b : x*y^2 = A*y^2+B)
    (c : 1 = A+B) (ne : x ≠ 1 ∨ y ≠ 1) :
    x+y = x*y*(1+x*y) ∧ A*(1+x*y) = 1 ∧ B*(1+x*y) = x*y := by
  have e : x ≠ y := by
    intro h
    subst y
    have nz : x ≠ 1 := by tauto
    have pos : 0 < x^2+B*(x+1) := by positivity
    apply (mul_ne_zero (sub_ne_zero.mpr nz) pos.ne')
    linear_combination a - x^2*c
  have h : x*y = A*(x+y) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr e)
    linear_combination a - b
  have k : B = A*(x*y) := by linear_combination x*h - a
  have l : A*(1+x*y) = 1 := by linarith
  refine ⟨?_,l,?_⟩
  · linear_combination -(x+y)*l - (1+x*y)*h
  linear_combination (1+x*y)*k + x*y*l

private theorem swap_scalar {b q : ℝ} (hb : 0 < b) (ne : b ≠ 1)
    (hm : 0 < swapM p b) (hd : 0 < swapD p b)
    (a : (swapM p b+q*(swapM p b-1/(2*swapD p b)))*(1+b) = 1)
    (e : (-q*swapM p b/(2*swapD p b^2))*(1+b) = b)
    (pos : 0 < p) (mass : 0 < 1-2*p) :
    p*b*(b-1)*(b+2) = 2 ∧ q = swapValue p b := by
  let M := swapM p b
  let D := swapD p b
  have f : q*M*(1+b) = -2*b*D^2 := by
    change (-q*M/(2*D^2))*(1+b) = b at e
    have h : 0 < D := hd
    field_simp at e
    linarith
  refine ⟨?_,(eq_div_iff (mul_pos (by linarith : 0 < 1+b) hm).ne').mpr (by
    change q*((1+b)*M) = -2*b*D^2; linarith)⟩
  have g : ((1+b)*M-1)*M-2*b*D^2*M+b*D = 0 := by
    change (M+q*(M-1/(2*D)))*(1+b) = 1 at a
    have h : 0 < D := hd
    field_simp at a
    apply mul_left_cancel₀ (show 2*D ≠ 0 by positivity)
    linear_combination M*a - (2*D*M-1)*f
  apply mul_left_cancel₀ (mul_pos (mul_pos pos mass) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))).ne'
  unfold M D swapM swapD at g
  linear_combination g

def swapRoot (p : ℝ) :=
  let w := 27/p-10
  let u := (w + Real.sqrt (w^2-343)) ^ ((3:ℝ)⁻¹)
  (u+7/u-1)/3

theorem swap_radical {b : ℝ} (hb : 0 < b) (e : p*b*(b-1)*(b+2) = 2)
    (pos : 0 < p) (mass : 0 < 1-2*p) : b = swapRoot p := by
  let w := 27/p-10
  let d := Real.sqrt (w^2-343)
  let u := (w+d) ^ ((3:ℝ)⁻¹)
  have hw : 44 < w := by
    have l : 54 < 27/p := (lt_div_iff₀ pos).mpr (by linarith)
    unfold w; linarith
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hu : 0 < w+d := by linarith
  have t : u^3 = w+d := by
    simpa using Real.rpow_inv_natCast_pow hu.le (by decide : (3:ℕ) ≠ 0)
  have s : d^2 = w^2-343 := Real.sq_sqrt (by nlinarith)
  have pu : 0 < u := Real.rpow_pos_of_pos hu _
  have r : (7/u)^3 = w-d := by
    rw [div_pow,t,div_eq_iff hu.ne']
    linarith
  let y := u+7/u
  have py : 5 < y := by
    have a := sq_nonneg (2*u-5)
    have a' : 5*u < u^2+7 := by linarith
    unfold y
    rw [add_comm,← sub_lt_iff_lt_add,lt_div_iff₀ pu]
    linarith
  have cy : y^3-21*y = 2*w := by
    have j : u*(7/u) = 7 := by field_simp
    unfold y
    linear_combination t+r+3*(u+7/u)*j
  have pb : 1 < b := by
    by_contra! bad
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos pos hb).le (sub_nonpos.mpr bad))
      (by linarith : 0 ≤ b+2)]
  have cb : (3*b+1)^3-21*(3*b+1) = 2*w := by
    unfold w
    field_simp
    linear_combination 27*e
  have a : 0 < (3*b+1)^2 + (3*b+1)*y + y^2-21 := by
    nlinarith [mul_pos (by linarith : 0 < 3*b+1) (by linarith : 0 < y)]
  have z : 3*b+1 = y := by
    apply mul_right_cancel₀ a.ne'
    linear_combination cb-cy
  change b = (y-1)/3
  linarith

private theorem scale_stationary {r x y z m h q : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hz : 0 < z) (_hh : 0 < h)
    (e : 2*(r*y)-2*m*r = q*(r*(m-h)+m*(r-r*h^2/x^2))) :
    y/z*(x/z)^2 = (m/z+q*(m/z-1/(2*(z/h))))*(x/z)^2 + (-q*(m/z)/(2*(z/h)^2)) := by
  apply mul_left_cancel₀ hr.ne'
  field_simp at e ⊢
  linarith only [e]

theorem swap_formula : IsGreatest {c | (swap p hp hr).Valid c}
    (swapValue p (swapRoot p)) := by
  let C := swap p hp hr
  let q := C.negativePart
  have low : q < -1 := swap_low hp hr
  obtain ⟨f,hf,hl,hc⟩ := C.attained_below low
  let z := f 2
  let x := f 0/z
  let y := f 1/z
  let M := C.mean f/z
  let D := z/C.harmonic f
  let A := M+q*(M-1/(2*D))
  let B := -q*M/(2*D^2)
  have hz : 0 < z := hf 2
  have hx : 0 < x := div_pos (hf 0) hz
  have hy : 0 < y := div_pos (hf 1) hz
  have hm : 0 < M := div_pos (C.mean_pos hf) hz
  have hh : 0 < C.harmonic f := one_div_pos.mpr (C.reciprocal_pos hf)
  have hd : 0 < D := div_pos hz hh
  have hb : 0 < B := div_pos (mul_pos (by linarith : 0 < -q) hm) (by positivity)
  have d := (C.critical_of_equal hf hl hc).2.2.2
  have u (i j : Fin 3) (a : (C.H *ᵥ f) i = C.π i*f j) :
      f j/z*(f i/z)^2 = A*(f i/z)^2+B := by
    apply scale_stationary (C.positive i) (hf i) hz hh
    rw [← a]
    exact d i
  have e0 : y*x^2 = A*x^2+B := u 0 1 (by simp [C,swap,H,mulVec,dotProduct,Fin.sum_univ_succ])
  have e1 : x*y^2 = A*y^2+B := u 1 0 (by simp [C,swap,H,mulVec,dotProduct,Fin.sum_univ_succ])
  have e2 : 1 = A+B := by
    have a := u 2 2 (by simp [C,swap,H,mulVec,dotProduct,Fin.sum_univ_succ])
    change z/z*(z/z)^2 = A*(z/z)^2+B at a
    simpa [hz.ne'] using a
  have ne : x ≠ 1 ∨ y ≠ 1 := by
    by_contra! e
    have a : f 0 = f 2 := (div_eq_one_iff_eq hz.ne').mp e.1
    have b : f 1 = f 2 := (div_eq_one_iff_eq hz.ne').mp e.2
    have l : C.cov f = 0 := by
      simp [C,cov,moment,mean,H,swap,mulVec,dotProduct,Fin.sum_univ_succ,a,b]
      ring
    change C.cov f = q at hc
    linarith
  obtain ⟨s,t,v⟩ := coefficients hx hy hb e0 e1 e2 ne
  let b := x*y
  have nb : b ≠ 1 := by
    intro w
    change x*y = 1 at w
    rw [w] at s
    have e : x = y := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [congrArg (fun a : ℝ => a^2) s] : (x-y)^2 = 0))
    rcases ne with l|l <;> apply l <;> linarith
  have em : M = swapM p b := by
    have a : M = p*(x+y)+(1-2*p) := by
      unfold M x y z
      simp [C,mean,swap,Fin.sum_univ_succ]
      have h := hf 2
      field_simp
      ring
    rw [a,s]
    unfold swapM b
    ring
  have ed : D = swapD p b := by
    have a : D = p*(1/x+1/y)+(1-2*p) := by
      unfold D x y z
      simp [C,harmonic,reciprocal,swap,Fin.sum_univ_succ]
      have i := hf 0
      have j := hf 1
      have k := hf 2
      field_simp
      ring
    have l : 1/x+1/y = 1+x*y := by field_simp; linarith
    rw [a,l]
    unfold swapD b
    ring
  unfold A at t
  unfold B at v
  rw [em,ed] at t v
  obtain ⟨c,r⟩ := swap_scalar (q := q) (mul_pos hx hy) nb (em ▸ hm) (ed ▸ hd) t v hp hr
  have w := swap_radical (mul_pos hx hy) c hp hr
  have hq : q = swapValue p (swapRoot p) := by rw [← w]; exact r
  rw [← hq]
  exact C.certified_sharp (by linarith : q < 0) le_rfl le_rfl
end
end PhyLean.Reversible
