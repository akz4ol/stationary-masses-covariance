import PathSupport
namespace TraceSeven
variable {K : Type} [Field K] {x y a b c u v w : K}
theorem proportional (p : x ≠ 0 ∨ y ≠ 0) (q : c ≠ 0)
    (n : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) (f : x*u+y*v = 0) (g : a*u+b*v+c*w = 0) :
    ∃ s : K, s ≠ 0 ∧ y*c = s*u ∧ -(x*c) = s*v ∧ x*b-y*a = s*w := by
  rcases p with h|h
  · have t : v ≠ 0 := by
      intro z
      have r := (mul_eq_zero.mp (show x*u = 0 by simpa [z] using f)).resolve_left h
      have k := (mul_eq_zero.mp (show c*w = 0 by simpa [z,r] using g)).resolve_left q
      exact n.elim (· r) (fun i => i.elim (· z) (· k))
    refine ⟨-(x*c)/v,div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h q)) t,?_,?_,?_⟩
    · field_simp
      linear_combination f
    · field_simp
    · field_simp
      linear_combination x*g-a*f
  have t : u ≠ 0 := by
    intro z
    have r := (mul_eq_zero.mp (show y*v = 0 by simpa [z] using f)).resolve_left h
    have k := (mul_eq_zero.mp (show c*w = 0 by simpa [z,r] using g)).resolve_left q
    exact n.elim (· z) (fun i => i.elim (· r) (· k))
  refine ⟨y*c/u,div_ne_zero (mul_ne_zero h q) t,?_,?_,?_⟩
  · field_simp
  · field_simp
    linear_combination -f
  · field_simp
    linear_combination b*f-y*g
#print axioms proportional
end TraceSeven
