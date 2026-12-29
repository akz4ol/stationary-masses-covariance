import GenericValue
import LinkValue
import Mathlib.RingTheory.AlgebraicIndependent.Defs
open PhyLean PhyLean.Reversible Polynomial
namespace GenericSeven
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def specialize (D : Reversible 3) (h : AlgebraicIndependent ℚ (inputs D)) : K →+* ℝ :=
  IsFractionRing.lift (g := (MvPolynomial.aeval (inputs D) : A →ₐ[ℚ] ℝ).toRingHom) h

theorem criticalValue (D : Reversible 3) (h : AlgebraicIndependent ℚ (inputs D))
    {q : ℝ} {f : Fin 3 → ℝ} (hn : q ≠ 0) (hf : D.critical q f) :
    letI := (specialize D h).toAlgebra
    (minpoly K q).natDegree = 7 ∧ Nonempty ((minpoly K q).Gal ≃* Equiv.Perm (Fin 7)) ∧
    q ∉ solvableByRad K ℝ := by
  let _ := (specialize D h).toAlgebra
  have coord (i : Fin 5) : algebraMap K ℝ (inc (MvPolynomial.X i)) = inputs D i := by
    change specialize D h (inc (MvPolynomial.X i)) = _
    exact (IsFractionRing.lift_algebraMap (K := K)
      (g := (MvPolynomial.aeval (inputs D) : A →ₐ[ℚ] ℝ).toRingHom) h (MvPolynomial.X i)).trans
      (MvPolynomial.aeval_X _ _)
  have ec : (algebraMap K ℝ).comp inc ∘ MvPolynomial.X = inputs D := funext coord
  have hp : P.map (algebraMap K ℝ) = chart (inputs D) := by
    rw [P,universal,Polynomial.map_map,maps,ec]
  have nv : D.septic (D.direction 0 1) ≠ 0 := by
    obtain ⟨p,_,ev,top⟩ := D.septic_polynomial
    have eq : P.map (algebraMap K ℝ) = C (D.π 2 ^ 7) * p := by
      rw [hp]
      apply Polynomial.funext
      intro s
      rw [identity,eval_mul,eval_C,ev]
    intro z
    have c : (P.map (algebraMap K ℝ)).coeff 7 = 0 := by
      rw [eq,coeff_C_mul,top,z,mul_zero]
    apply leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero genericS7.1.ne_zero
      (f := algebraMap K ℝ))
    rw [leadingCoeff,natDegree_map,degree,c]
  obtain ⟨mg,sg⟩ := D.score_moments hn hf
  obtain ⟨a,s,t,kind,u,k,r⟩ := D.projective_cover mg sg (D.septic_critical hn hf)
  rcases kind with rfl|⟨rfl,rfl⟩
  · have root : aeval s P = 0 := by
      rw [aeval_def,← eval_map,hp,identity,r,mul_zero]
    have rel : aeval s N = q * aeval s M := by
      have g := link D hn hf u k
      rw [aeval_def,aeval_def,← eval_map,← eval_map,N,M,Polynomial.map_map,Polynomial.map_map]
      simp only [num,den,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_neg,
        Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,
        RingHom.comp_apply,coord]
      exact g
    exact ((genericValue root).2 q rel).2
  exact (nv r).elim

theorem optimum (D : Reversible 3) (h : AlgebraicIndependent ℚ (inputs D))
    (indef : ¬ D.H.PosSemidef) (low : D.negativePart < -1) :
    letI := (specialize D h).toAlgebra
    (minpoly K D.negativePart).natDegree = 7 ∧
    Nonempty ((minpoly K D.negativePart).Gal ≃* Equiv.Perm (Fin 7)) ∧
    D.negativePart ∉ solvableByRad K ℝ := by
  obtain ⟨f,hf⟩ := D.critical_below_floor indef low
  exact criticalValue D h (by linarith) hf
theorem optimumNoRadicalRoot (D : Reversible 3) (h : AlgebraicIndependent ℚ (inputs D))
    (indef : ¬ D.H.PosSemidef) (low : D.negativePart < -1)
    {E : Type} [Field E] [Algebra K E] {x : E} :
    letI := (specialize D h).toAlgebra
    aeval x (minpoly K D.negativePart) = 0 → x ∉ solvableByRad K E := by
  let _ := (specialize D h).toAlgebra
  obtain ⟨d,⟨iso⟩,_⟩ := optimum D h indef low
  have i : IsIntegral K D.negativePart := by
    by_contra ne
    rw [minpoly.eq_zero ne,natDegree_zero] at d
    contradiction
  intro hx rad
  have := isSolvable_gal_of_irreducible rad (minpoly.irreducible i) hx
  exact Equiv.Perm.not_isSolvable (Fin 7) (by simp; exact_mod_cast (by decide : 5 ≤ 7))
    (Group.isSolvable_of_surjective (f := iso.toMonoidHom) iso.surjective)

#print axioms optimumNoRadicalRoot
#print axioms genericS7
#print axioms genericValue
#print axioms optimum
end
end GenericSeven
