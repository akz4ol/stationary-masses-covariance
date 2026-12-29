import PathPencil
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
open Polynomial HeightDet
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 1600000
def binary (a b c : ℚ[X]) : Q2 := C a * X^2 + C b * X + C c
def primitive3 (a b c : ℚ[X]) := ∀ z : AlgebraicClosure ℚ,
  aeval z a = 0 → aeval z b = 0 → aeval z c = 0 → False
variable {a b c : ℚ[X]}
theorem binaryCoeffs (a b c : ℚ[X]) :
    (binary a b c).coeff 2 = a ∧ (binary a b c).coeff 1 = b ∧
      (binary a b c).coeff 0 = c := by
  simp [binary,coeff_C]

theorem noVertical (p : primitive3 a b c) {U : Q2} (dv : U ∣ binary a b c)
    (t : ¬ IsUnit U) : 0 < U.natDegree := by
  by_contra! h
  let q := U.coeff 0
  have z : U = C q := eq_C_of_natDegree_eq_zero (by omega)
  have nu : ¬IsUnit q := fun e => t (z.symm ▸ e.map C)
  have d : ∀ n, q ∣ (binary a b c).coeff n :=
    (C_dvd_iff_dvd_coeff q _).mp (z ▸ dv)
  have n : ¬IsCoprime q q := fun r => nu (r.isUnit_of_dvd' (dvd_refl q) (dvd_refl q))
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ (AlgebraicClosure ℚ) q q] at n
  push Not at n
  obtain ⟨x,e⟩ := n
  have g (j : ℕ) : aeval x ((binary a b c).coeff j) = 0 := by
    obtain ⟨v,f⟩ := d j
    rw [f,map_mul,e.1,zero_mul]
  obtain ⟨i,j,k⟩ := binaryCoeffs a b c
  exact p x (i ▸ g 2) (j ▸ g 1) (k ▸ g 0)

theorem binarySplit (p : primitive3 a b c) (n : a ≠ 0)
    (r : ¬Irreducible (binary a b c)) :
    ∃ x y u v : ℚ[X], a = x*u ∧ b = x*v+y*u ∧ c = y*v := by
  have d : (binary a b c).natDegree = 2 := natDegree_quadratic n
  have z : ¬IsUnit (binary a b c) := by
    intro t
    have := natDegree_eq_zero_of_isUnit t
    omega
  have q : ¬∀ U V, binary a b c = U*V → IsUnit U ∨ IsUnit V := fun h => r ⟨z,h⟩
  push Not at q
  obtain ⟨U,V,e,g,h⟩ := q
  have i := noVertical p (show U ∣ binary a b c from ⟨V,e⟩) g
  have j := noVertical p (show V ∣ binary a b c from ⟨U,e.trans (mul_comm _ _)⟩) h
  rw [e,natDegree_mul (by intro l; simp [l] at i) (by intro l; simp [l] at j)] at d
  obtain ⟨x,y,l⟩ := exists_eq_X_add_C_of_natDegree_le_one (show U.natDegree ≤ 1 by omega)
  obtain ⟨u,v,m⟩ := exists_eq_X_add_C_of_natDegree_le_one (show V.natDegree ≤ 1 by omega)
  have w : binary a b c = binary (x*u) (x*v+y*u) (y*v) := by
    rw [e,l,m,binary]
    simp only [map_mul,map_add]
    ring
  have b₁ := binaryCoeffs a b c
  rw [w] at b₁
  obtain ⟨s,t,f⟩ := binaryCoeffs (x*u) (x*v+y*u) (y*v)
  exact ⟨x,y,u,v,b₁.1.symm.trans s,b₁.2.1.symm.trans t,b₁.2.2.symm.trans f⟩
#print axioms binarySplit
end
end TraceSeven
