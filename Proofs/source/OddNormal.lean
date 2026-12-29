import ParaSquare
import Mathlib.RingTheory.Coprime.Lemmas
open Polynomial
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1800000
variable {A B F G : ℚ[X]} {c : ℚ}

theorem evenFactors (co : IsCoprime F G) (an : A ≠ 0) (cn : c ≠ 0)
    (e : F*G = C c * A^2) :
    ∃ x y : ℕ, F.natDegree = 2*x ∧ G.natDegree = 2*y := by
  have t : F*G ≠ 0 := e.trans_ne (mul_ne_zero (C_ne_zero.mpr cn) (pow_ne_zero _ an))
  obtain ⟨f,g⟩ := mul_ne_zero_iff.mp t
  have dv : A ∣ F*G := by rw [e,sq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨U,V,u,v,r⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  have ua : U ∣ A := ⟨V,r⟩
  have va : V ∣ A := ⟨U,r.trans (mul_comm U V)⟩
  have uu : U^2 ∣ F := by
    apply (co.of_isCoprime_of_dvd_left u).pow_left.dvd_of_dvd_mul_right
    rw [e]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ua _) _
  have vv : V^2 ∣ G := by
    apply (co.symm.of_isCoprime_of_dvd_left v).pow_left.dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd va _) _
  have l := natDegree_le_of_dvd uu f
  have m := natDegree_le_of_dvd vv g
  rw [natDegree_pow] at l m
  have eq := congrArg natDegree e
  rw [natDegree_mul f g,natDegree_C_mul cn,natDegree_pow,r,
    natDegree_mul (ne_zero_of_dvd_ne_zero an ua) (ne_zero_of_dvd_ne_zero an va)] at eq
  exact ⟨U.natDegree,V.natDegree,by omega,by omega⟩

theorem oddImpossible (co : IsCoprime F G) (an : A ≠ 0) (cn : c ≠ 0)
    (e : F*G = C c*A^2) (f : F.natDegree ≤ 7) (g : G.natDegree ≤ 7)
    (d : max A.natDegree B.natDegree = 7) {b : ℚ}
    (z : F-G = C 2*(B+C b*A)) : False := by
  obtain ⟨x,y,l,m⟩ := evenFactors co an cn e
  have e₁ := natDegree_mul_le (p := F) (q := G)
  rw [e,natDegree_C_mul cn,natDegree_pow] at e₁
  have u : B = C (1/2:ℚ)*(F-G)-C b*A := by rw [z,← mul_assoc,← map_mul]; norm_num
  have h : B.natDegree ≤ 6 := by
    conv_lhs => rw [u]
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by omega)))
      ((natDegree_C_mul_le _ _).trans (by omega))
  omega
#print axioms oddImpossible
end
end TraceSeven.Contact
