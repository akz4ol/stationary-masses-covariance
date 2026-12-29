import Half
import Universal
open Polynomial GenericSeven IntermediateField
namespace PhyLean.Reversible
noncomputable section
variable (D : Reversible 3)

def HasHalf := ∃ i, D.π i = 1/2

theorem half_slope (r : D.RationalJoint) (h : ¬ D.H.PosSemidef) (half : D.HasHalf)
    {s : ℝ} (e : D.septic (D.direction 1 s) = 0) : DegreeAtMost 4 s := by
  have rat (i) : inputs D i ∈ BaseQ := by
    fin_cases i
    · exact D.rat_mass r 0
    · exact D.rat_mass r 1
    · exact r 0 1
    · exact r 0 2
    · exact r 1 2
  choose v hv using fun i => IntermediateField.mem_bot.mp (rat i)
  have eq : algebraMap ℚ ℝ ∘ v = inputs D := funext hv
  have hp : (chart v).map (algebraMap ℚ ℝ) = chart (inputs D) := by rw [maps,eq]
  have nz : chart v ≠ 0 := by
    intro z
    have E := D.chart_zero_iff.mp (fun t => by
      have u := identity D t
      rw [← hp,z,Polynomial.map_zero,eval_zero] at u
      exact (mul_eq_zero.mp u.symm).resolve_left (pow_ne_zero _ (D.positive 2).ne'))
    have w : D.H = Matrix.vecMulVec D.π (star D.π) := by
      ext i j; simp [E,Matrix.vecMulVec]
    exact h (w.symm ▸ Matrix.posSemidef_vecMulVec_self_star D.π)
  have a : (v 0 : ℝ) = D.π 0 := hv 0
  have b : (v 1 : ℝ) = D.π 1 := hv 1
  have br : ∃ t, HalfMass.branch (v 0) (v 1) t := by
    obtain ⟨i,hi⟩ := half
    fin_cases i
    · refine ⟨-1,.inr ⟨.inl ?_,rfl⟩⟩
      apply (algebraMap ℚ ℝ).injective; simp only [map_div₀,map_one,map_ofNat]; exact a.trans hi
    · refine ⟨-1,.inr ⟨.inr ?_,rfl⟩⟩
      apply (algebraMap ℚ ℝ).injective; simp only [map_div₀,map_one,map_ofNat]; exact b.trans hi
    · refine ⟨1,.inl ⟨?_,rfl⟩⟩
      have tot := D.total
      simp [Fin.sum_univ_succ] at tot hi
      have w : (v 0 : ℝ) + (v 1 : ℝ) = 1/2 := by linarith
      apply (algebraMap ℚ ℝ).injective; simp only [map_add,map_div₀,map_one,map_ofNat]; exact w
  obtain ⟨t,ht⟩ := br
  obtain ⟨q,f,n,d⟩ := HalfMass.residual ht nz
  have root : aeval s (chart v) = 0 := by
    rw [aeval_def,← eval_map,hp,identity,e,mul_zero]
  rw [f,map_mul,map_pow,map_sub,aeval_X,aeval_C] at root
  rcases mul_eq_zero.mp root with k|k
  · have u := sub_eq_zero.mp (eq_zero_of_pow_eq_zero k)
    exact (bound_of_rat (IntermediateField.mem_bot.mpr ⟨t,u.symm⟩)).mono (by decide)
  exact bound_of_poly k n d

variable (C : Reversible 3)
theorem half_interior (half : C.HasHalf) (r : C.RationalJoint) (h : ¬ C.H.PosSemidef)
    {g : Fin 3 → ℝ} (z : C.septic g = 0) (mg : C.mean g = 0) (sg : C.second g = 1)
    (jg : C.third g ≠ 0) (lt : ∀ i, g i < C.recoveryMean g) :
    DegreeAtMost 4 (C.cov (C.recover g)) := by
  obtain ⟨a,s,t,l,u,k,e⟩ := C.projective_cover mg sg z
  have y : DegreeAtMost 4 s := by
    rcases l with rfl|⟨_,rfl⟩
    · exact C.half_slope r h half e
    exact (bound_of_rat (one_mem BaseQ)).mono (by decide)
  apply y.in_simple
  let K := ℚ⟮s⟯
  have m (i) : C.π i ∈ K := (show BaseQ ≤ K from bot_le) (C.rat_mass r i)
  have x : a ∈ K := by
    rcases l with rfl|⟨rfl,_⟩
    · exact one_mem _
    exact zero_mem _
  have ms : s ∈ K := mem_adjoin_simple_self _ _
  have v (i) : C.direction a s i ∈ K := by
    fin_cases i
    · exact x
    · exact ms
    exact div_mem (neg_mem (add_mem (mul_mem (m 0) x) (mul_mem (m 1) ms))) (m 2)
  exact C.recover_cov_mem r K v k u sg jg lt

theorem half_candidate (half : C.HasHalf) (r : C.RationalJoint) (h : ¬ C.H.PosSemidef) {q : ℝ}
    (e : q ∈ C.septicRoots) : DegreeAtMost 4 q := by
  rcases e with (a|b)|⟨g,z,mg,sg,jg,lt,k⟩
  · exact (C.tangent_degree r a).mono (by decide)
  · exact (bound_of_rat (C.rational_face r b)).mono (by decide)
  rw [← k.2.2.1]
  exact C.half_interior half r h z mg sg jg lt

/-- The true sharp coefficient, including positive definite and singular cases. -/
theorem half_degree (half : C.HasHalf) (r : C.RationalJoint) :
    ∃ q, IsGreatest {c | C.Valid c} q ∧ DegreeAtMost 4 q := by
  by_cases p : C.H.PosDef
  · exact ⟨_,C.sharp p (by decide),(bound_of_rat (C.rational_positive r p)).mono (by decide)⟩
  by_cases s : C.H.PosSemidef
  · exact ⟨_,C.singular_sharp s p,(bound_of_rat (zero_mem BaseQ)).mono (by decide)⟩
  exact ⟨_,(C.negative_sharp s).2,C.half_candidate half r s (C.septic_formula s).1⟩

#print axioms half_degree
end
end PhyLean.Reversible
