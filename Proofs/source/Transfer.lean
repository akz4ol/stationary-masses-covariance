import Lower
import Cover
open Polynomial Module IntermediateField PhyLean PhyLean.Reversible GenericSeven HilbertLocal PositiveRegion HeightCount
namespace HalfMass
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem transferDegree {p N M : F[X]} (d : p.natDegree = 7)
    (ip : Irreducible p)
    (n : N.natDegree ≤ 6) (m : M.natDegree ≤ 6)
    (h : N.eval 1 ≠ 0) (z : M.eval 1 = 0) (w : M.eval 0 ≠ 0)
    {s q : E} (r : aeval s p = 0) (e : aeval s N = q * aeval s M) :
    (minpoly F q).natDegree = 7 := by
  have i : IsIntegral F s := (show IsAlgebraic F s from ⟨p,ip.ne_zero,r⟩).isIntegral
  have dv := minpoly.dvd F s r
  have ds : (minpoly F s).natDegree = 7 := by
    have a := (minpoly.irreducible i).associated_of_dvd ip dv
    exact (le_antisymm (natDegree_le_of_dvd dv ip.ne_zero)
      (natDegree_le_of_dvd a.symm.dvd (minpoly.ne_zero i))).trans d
  have small (P : F[X]) (a : P.natDegree ≤ 6) (u : aeval s P = 0) : P = 0 := by
    by_contra ne
    have l := natDegree_le_of_dvd (minpoly.dvd F s u) ne
    omega
  have den : aeval s M ≠ 0 := by
    intro t
    exact w (by rw [small M m t,eval_zero])
  have mem (P : F[X]) : aeval s P ∈ F⟮s⟯ := by
    let x : F⟮s⟯ := ⟨s,mem_adjoin_simple_self _ _⟩
    have t := aeval_algHom_apply (F⟮s⟯).val x P
    change aeval s P = _ at t
    rw [t]
    exact (aeval x P).property
  have u : q ∈ F⟮s⟯ := by
    rw [← (div_eq_iff den).mpr e]
    exact div_mem (mem N) (mem M)
  have := IntermediateField.adjoin.finiteDimensional i
  have j : IsIntegral F q := IntermediateField.isIntegral_iff.mp
    (IsIntegral.of_finite F (⟨q,u⟩ : F⟮s⟯))
  have sub : F⟮q⟯ ≤ F⟮s⟯ := adjoin_simple_le_iff.mpr u
  have sz : finrank F F⟮s⟯ = 7 := (IntermediateField.adjoin.finrank i).trans ds
  have fac := IntermediateField.finrank_dvd_of_le_right sub
  rw [sz] at fac
  have eq : finrank F F⟮q⟯ = 7 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp fac with l|l
    · have base : q ∈ (⊥ : IntermediateField F E) :=
        (IntermediateField.finrank_eq_one_iff.mp l) ▸ mem_adjoin_simple_self F q
      obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp base
      have a₁ : (N - C a * M).natDegree ≤ 6 :=
        (natDegree_sub_le _ _).trans (max_le n (natDegree_mul_le.trans (by simpa using m)))
      have a₂ := small _ a₁ (by rw [map_sub,map_mul,aeval_C,e,sub_self])
      exact (h (by rw [sub_eq_zero.mp a₂,eval_mul,z,mul_zero])).elim
    exact l
  exact (IntermediateField.adjoin.finrank j).symm.trans eq

theorem recoverDegree (D : Reversible 3) {v : Fin 5 → ℚ}
    (ip : Irreducible (chart v)) (deg : (chart v).natDegree = 7)
    (e : eval 1 (num v) ≠ 0) (w : eval 0 (den v) ≠ 0) (coord : algebraMap ℚ ℝ ∘ v = inputs D)
    (indef : ¬ D.H.PosSemidef) (low : D.negativePart < -1) :
    (minpoly ℚ D.negativePart).natDegree = 7 := by
  obtain ⟨f,hf⟩ := D.critical_below_floor indef low
  have hn : D.negativePart ≠ 0 := by linarith
  have hp : (chart v).map (algebraMap ℚ ℝ) = chart (inputs D) := by rw [maps,coord]
  have nv : D.septic (D.direction 0 1) ≠ 0 := by
    obtain ⟨p,_,ev,top⟩ := D.septic_polynomial
    have eq : (chart v).map (algebraMap ℚ ℝ) = C (D.π 2 ^ 7) * p := by
      rw [hp]
      apply Polynomial.funext
      intro s
      rw [identity,eval_mul,eval_C,ev]
    intro z
    have c : ((chart v).map (algebraMap ℚ ℝ)).coeff 7 = 0 := by
      rw [eq,coeff_C_mul,top,z,mul_zero]
    apply leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero (f := algebraMap ℚ ℝ)
      (show chart v ≠ 0 by intro e; simp [e] at deg))
    rw [leadingCoeff,natDegree_map,deg,c]
  obtain ⟨mg,sg⟩ := D.score_moments hn hf
  obtain ⟨a,s,t,kind,u,k,r⟩ := D.projective_cover mg sg (D.septic_critical hn hf)
  rcases kind with rfl|⟨rfl,rfl⟩
  · have root : aeval s (chart v) = 0 := by
      rw [aeval_def,← eval_map,hp,identity,r,mul_zero]
    have rel : aeval s (num v) = D.negativePart * aeval s (den v) := by
      rw [aeval_def,aeval_def,← eval_map,← eval_map,mapNum,mapDen,coord]
      exact link D hn hf u k
    exact transferDegree deg ip (six v).1 (six v).2 e (repeated v)
      w root rel
  exact (nv r).elim

def reducibles (H : ℕ) := (points H).filter fun u =>
  (chart u).natDegree = 7 ∧ ¬ Irreducible (chart u)
def boundary : Param := universal.leadingCoeff * obstruction
theorem boundary_ne : boundary ≠ 0 := by
  apply mul_ne_zero _ obstruction_ne
  apply leadingCoeff_ne_zero.mpr
  intro z
  have := dU
  simp [z] at this

theorem reduce (H : ℕ) : (exceptions 7 H).card ≤
    (reducibles H).card + boundary.totalDegree * H^5 := by
  let t := (points H).filter fun u => MvPolynomial.eval u boundary = 0
  have sub : exceptions 7 H ⊆ reducibles H ∪ t := by
    intro u hu
    obtain ⟨m,h,q,hq,_,d⟩ := Finset.mem_filter.mp hu
    by_cases a : MvPolynomial.eval u boundary = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,a⟩)
    rw [boundary,map_mul,testEval] at a
    have deg := (transport u (left_ne_zero_of_mul a)).1
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,deg,?_⟩)
    intro ip
    obtain ⟨_,ind,low,_⟩ := PositiveRegion.interior _ h
    have r := right_ne_zero_of_mul a
    have s := recoverDegree (realize _ h) ip deg (left_ne_zero_of_mul r)
      (right_ne_zero_of_mul r) (coords _ h).symm ind low
    rw [hq.unique ((realize _ h).negative_sharp ind).2,s] at d
    exact (lt_irrefl _ d)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (hypersurface boundary_ne H) _))

#print axioms reduce
end
end HalfMass
