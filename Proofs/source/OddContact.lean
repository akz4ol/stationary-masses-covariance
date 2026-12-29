import OddNormal
open Polynomial
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2000000
structure Frame (A B R : ℚ[X]) : Prop where
  top : max A.natDegree B.natDegree = 7
  low : 6 ≤ A.natDegree
  size : R.natDegree ≤ 7
  cop : IsCoprime A B
  indep : ∀ x y z : ℚ, C x*A+C y*B+C z*R = 0 → x=0 ∧ y=0 ∧ z=0

structure Code where
  u : ℚ
  v : ℚ
  w : ℚ
  deriving DecidableEq

def solves (A B R D : ℚ[X]) (q : Code) :=
  q.w ≠ 0 ∧ D^2 = B^2 + A*(C q.u*A + C q.v*B + C q.w*R)
variable {A B R D : ℚ[X]} {q : Code}
theorem Frame.nz (f : Frame A B R) : A ≠ 0 := by
  intro e
  have a := f.low
  simp [e] at a

theorem Frame.bound (f : Frame A B R) (s : solves A B R D q) : D.natDegree ≤ 7 := by
  have a := (max_eq_iff.mp f.top)
  have c {P : ℚ[X]} (x : ℚ) (b : P.natDegree ≤ 7) : (C x*P).natDegree ≤ 7 :=
    (natDegree_C_mul_le _ _).trans b
  have z : (D^2).natDegree ≤ 14 := by
    rw [s.2]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [natDegree_pow]; omega
    apply natDegree_mul_le.trans
    rw [show 14 = 7+7 by decide]
    apply Nat.add_le_add (by omega : A.natDegree ≤ 7)
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans
      (max_le (c _ (by omega)) (c _ (by omega)))) (c _ f.size)
  rw [natDegree_pow] at z
  omega

theorem Frame.cross (f : Frame A B R) (s : solves A B R D q) (a b c : ℚ)
    (e : (D+C a*A+B+C b*A)*(D+C a*A-(B+C b*A)) = C c*A^2) :
    c = 0 := by
  by_contra n
  let F := D+C a*A+B+C b*A
  let G := D+C a*A-(B+C b*A)
  have z : F-G = C 2*(B+C b*A) := by unfold F G; rw [map_ofNat]; ring
  have co : IsCoprime F G := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ACQ]
    intro x
    by_contra! h
    have y := congrArg (aeval x) e
    change aeval x (F*G) = _ at y
    rw [map_mul,h.1,zero_mul,map_mul,aeval_C,map_pow] at y
    have u := (mul_eq_zero.mp y.symm).resolve_left
      ((map_ne_zero_iff _ (algebraMap ℚ ACQ).injective).mpr n)
    have r : aeval x A = 0 := by simpa using u
    have v := congrArg (aeval x) z
    simp only [map_sub,map_add,map_mul,h.1,h.2,r,mul_zero,add_zero,sub_self,aeval_C] at v
    have l := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ACQ _ _).mp f.cop x
    exact (l.resolve_left (not_not.mpr r)) ((mul_eq_zero.mp v.symm).resolve_left
      ((map_ne_zero_iff _ (algebraMap ℚ ACQ).injective).mpr (by norm_num)))
  have t := f.bound s
  have j := f.top
  have b₁ := (natDegree_C_mul_le a A).trans (show A.natDegree ≤ 7 by omega)
  have b₂ := (natDegree_C_mul_le b A).trans (show A.natDegree ≤ 7 by omega)
  have v : (D+C a*A).natDegree ≤ 7 := (natDegree_add_le _ _).trans (max_le t b₁)
  exact oddImpossible co f.nz n e ((natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le v (by omega))) b₂))
    ((natDegree_sub_le _ _).trans (max_le v
      ((natDegree_add_le _ _).trans (max_le (by omega) b₂)))) f.top z
#print axioms Frame.cross
end
end TraceSeven.Contact
