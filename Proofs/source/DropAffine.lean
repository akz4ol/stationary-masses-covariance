import LineOffsets
open Polynomial HeightDet NormCount FixedMass Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {i : Idx} {H : ℕ}
theorem leadForm (h : valid i) :
    ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ x y t : ℚ,
      (P (alpha i) (beta i) (gamma i) x y t).coeff 7 = a*x+b*y+c*t := by
  have u : Mass (alpha i) (beta i) (gamma i) := h.1
  let A (x y t : ℚ) := (P (alpha i) (beta i) (gamma i) x y t).coeff 7
  have e (x y t : ℚ) : A x y t = A 1 0 0*x+A 0 1 0*y+A 0 0 1*t := by
    unfold A
    rw [linearNet u x y t]
    simp only [coeff_add,coeff_C_mul]
    ring
  refine ⟨_,_,_,?_,e⟩
  by_contra! z
  obtain ⟨x,y,t,d⟩ := full u
  have v := e x y t
  rw [z.1,z.2.1,z.2.2,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at v
  unfold A at v
  rw [← d,← leadingCoeff] at v
  have w := leadingCoeff_eq_zero.mp v
  rw [w,natDegree_zero] at d
  contradiction

theorem dropConstraint (hi : i ∈ slices H) :
    ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ v : Pair,
      (original i v).coeff 7 = a*v.1 + b*v.2 + c := by
  have p : i.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp (mem_filter.mp hi).1).1).1
  have nz : (i.1:ℚ) ≠ 0 := by exact_mod_cast p
  have h := (mem_filter.mp hi).2
  obtain ⟨a,b,c,n,e⟩ := leadForm h
  let t := i.2.2.2/(i.1:ℚ)-beta i*gamma i
  refine ⟨a/i.1,b/i.1,c*t-a*(alpha i*beta i)-b*(alpha i*gamma i),?_,?_⟩
  · rcases n with q|q|q
    · exact Or.inl (div_ne_zero q nz)
    · exact Or.inr (Or.inl (div_ne_zero q nz))
    by_cases u : a = 0
    swap
    · exact Or.inl (div_ne_zero u nz)
    by_cases v : b = 0
    swap
    · exact Or.inr (Or.inl (div_ne_zero v nz))
    right; right
    rw [u,v,zero_mul,zero_mul,sub_zero,sub_zero]
    exact mul_ne_zero q (sub_ne_zero.mpr h.2)
  intro v
  rw [original,e]
  unfold t
  ring
#print axioms dropConstraint
end
end TraceSeven
