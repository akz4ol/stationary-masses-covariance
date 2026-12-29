import Census
import ScopeTest
import HalfDegree
open HeightCount HilbertLocal PositiveRegion Finset
namespace HalfMass
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

abbrev Sample := (ℕ × ℕ) × (Fin 3 → ℕ)
def family (n : ℕ) := pairs n ×ˢ Fintype.piFinset (fun _ : Fin 3 => box n)
def full (x : Sample) : Raw := (x.1, Fin.cons x.1.2 x.2)

theorem size (n : ℕ) : n^5 ≤ 13*(family n).card := by
  rw [family,card_product,Fintype.card_piFinset]
  simp only [box_card,prod_const,card_univ,Fintype.card_fin]
  convert Nat.mul_le_mul_right (n^3) (many n) using 1 <;> ring

variable {n : ℕ} {x y : Sample}
theorem lift (h : x ∈ family n) : full x ∈ samples n := by
  obtain ⟨hp,hx⟩ := mem_product.mp h
  refine mem_product.mpr ⟨hp,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact (mem_product.mp (mem_filter.mp hp).1).2
  | succ j => exact Fintype.mem_piFinset.mp hx j

def weight : Fin 5 → ℤ := ![400,400,397,2,2]
def sign (i : Fin 5) : ℤ := if i = 1 then -1 else 1
def perturb (k : ℕ) (z : Sample) : Point :=
  fun i => (weight i : ℚ)/1600 + (sign i : ℚ) * ray (full z) i/k

theorem inj {k : ℕ} (hk : 0 < k) : Set.InjOn (perturb k) (family n) := by
  intro x hx y hy e
  have h : full x = full y := by
    apply uniqueRay (lift hx) (lift hy)
    funext i
    have a : (sign i : ℚ) ≠ 0 := by unfold sign; split <;> norm_num
    have b : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    exact mul_left_cancel₀ a ((div_left_inj' b).mp
      (add_left_cancel (congrFun e i) : (sign i : ℚ)*ray (full x) i/k =
        (sign i : ℚ)*ray (full y) i/k))
  refine Prod.ext ?_ ?_
  · have a := congrArg Prod.fst h
    exact a
  funext i
  exact congrFun (congrArg Prod.snd h) i.succ

theorem half (k : ℕ) (x : Sample) :
    perturb k x 0 + perturb k x 1 = 1/2 := by
  have e : ray (full x) 1 = ray (full x) 0 := by
    have w : v (full x) 1 = v (full x) 0 := rfl
    rw [ray,ray,w]
  simp only [perturb,e]
  norm_num [weight,sign]
  ring

theorem near {k : ℕ} (hk : 0 < k) (hx : x ∈ family n) :
    dist (realPoint (perturb k x)) AuditScope.u < 1/(k : ℝ) := by
  have r : (0:ℝ) < total (full x) := by exact_mod_cast (totalBounds (lift hx)).1
  rw [dist_pi_lt_iff (by positivity)]
  intro i
  have a : AuditScope.u i = (weight i : ℝ)/1600 := by
    fin_cases i <;> norm_num [AuditScope.u,weight]
  have b : |(sign i : ℝ)| = 1 := by unfold sign; split <;> norm_num
  rw [Real.dist_eq,a]
  change |(perturb k x i : ℝ) - (weight i : ℝ)/1600| < _
  simp [perturb,ray,abs_div,abs_mul,b]
  have t : 143*(v (full x) i : ℝ) ≤ total (full x) := by exact_mod_cast inside (full x) i
  rw [← one_div]
  apply (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<k)).mpr
  rw [div_lt_iff₀ r]
  linarith

theorem height {k H : ℕ} (hk : 0 < k) (hx : x ∈ family n)
    (hH : 1600*k*716*n ≤ H) (h : realPoint (perturb k x) ∈ region) :
    perturb k x ∈ points H := by
  have t := totalBounds (lift hx)
  refine enter (d := 1600*k*total (full x)) (mem_Icc.mpr ⟨by have := t.1; exact Nat.mul_pos (by positivity) this,?_⟩) (cube h) ?_
  · rw [mul_assoc (1600*k)] at hH
    exact (Nat.mul_le_mul_left _ t.2).trans hH
  intro i
  refine ⟨weight i * k * total (full x) + 1600*sign i*v (full x) i,?_⟩
  have r : (0:ℚ) < total (full x) := by exact_mod_cast t.1
  unfold perturb ray
  push_cast
  field_simp
