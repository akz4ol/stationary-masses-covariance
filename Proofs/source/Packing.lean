import HeightBox
import Grid143
open Finset HilbertLocal Polynomial
namespace HeightCount
noncomputable section
set_option maxHeartbeats 1500000

def pack (m : ℕ) (k : Fin 5 → ℤ) (x : Raw) : Point :=
  fun i => grid m k i + 143 * ray x i / (D m : ℚ)

variable {n : ℕ} {x : Raw} (m : ℕ) (k : Fin 5 → ℤ)
theorem packInj : Set.InjOn (pack m k) (samples n) := by
  intro x hx y hy h
  apply uniqueRay hx hy
  funext i
  have nd : (D m : ℚ) ≠ 0 := by exact_mod_cast (posD m).ne'
  exact mul_left_cancel₀ (by norm_num : (143:ℚ) ≠ 0)
    ((div_left_inj' nd).mp (add_left_cancel (congrFun h i) :
      143 * ray x i / (D m : ℚ) = 143 * ray y i / (D m : ℚ)))

theorem packSat (hx : x ∈ samples n) (i : Fin 5) :
    sat (C (pack m k x i)) (C (base i)) := by
  obtain ⟨a,b,ab⟩ := unit hx
  have ha : a ≠ 0 := by intro e; rw [e,mul_zero] at ab; omega
  rw [pack,map_add,← add_zero (C (base i))]
  apply (gridSat m k i).add
  refine ⟨D m * (total x * a), C (143*(v x i:ℤ)*a),
    mul_ne_zero (posD m).ne' (mul_ne_zero (by exact_mod_cast (totalBounds hx).1.ne') ha),?_,?_,?_⟩
  · intro K _ h f
    have t : (143:K[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* K[X]) h
    rw [ab]
    simp [D,t]
  · rw [Polynomial.map_C,← map_mul]
    congr 1
    have p : (D m : ℚ) ≠ 0 := by exact_mod_cast (posD m).ne'
    have r : (total x : ℚ) ≠ 0 := by exact_mod_cast (totalBounds hx).1.ne'
    simp only [ray,Algebra.algebraMap_eq_smul_one]
    simp
    field_simp
  · intro K _ h f
    have t : (143:K[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : K →+* K[X]) h
    simp [t]

theorem packHeight (hx : x ∈ samples n) (h : ∀ i, 0 < pack m k x i ∧ pack m k x i ≤ 1) :
    pack m k x ∈ points ((D m).toNat * 716 * n) := by
  have h₀ := totalBounds hx
  have hm := posD m
  refine enter (d := (D m).toNat * total x)
    (mem_Icc.mpr ⟨Nat.mul_pos (by omega) h₀.1,by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₀.2⟩) h ?_
  intro i
  refine ⟨(base i + 143*k i)*(total x:ℤ) + 143*v x i,?_⟩
  have p : (D m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have r : (total x : ℚ) ≠ 0 := by exact_mod_cast h₀.1.ne'
  unfold pack grid ray
  push_cast
  rw [show ((D m).toNat:ℚ) = (D m : ℚ) by exact_mod_cast Int.toNat_of_nonneg hm.le]
  field_simp

theorem close (hx : x ∈ samples n) :
    dist (realPoint (pack m k x)) (realPoint (grid m k)) < 143 / (D m : ℝ) := by
  have p : 0 < (D m : ℝ) := by exact_mod_cast posD m
  have r : 0 < (total x : ℝ) := by exact_mod_cast (totalBounds hx).1
  rw [dist_pi_lt_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  simp [realPoint,pack,ray,abs_of_nonneg (by positivity : (0:ℝ) ≤ 143 * ((v x i : ℝ) / total x) / D m)]
  have t : 143*(v x i : ℝ) ≤ total x := by exact_mod_cast inside x i
  field_simp
  linarith
end
end HeightCount
