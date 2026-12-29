import ProjectRows
import PlaneTotal
open Polynomial Finset Sectional TraceSeven.Lattice FixedMass
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2400000
theorem actualFree {a b c : ℚ} (u : Mass a b c) :
    Free (P a b c 1 0 0) (P a b c 0 1 0) (P a b c 0 0 1) := by
  intro z
  by_contra! w
  have q := u.map (algebraMap ℚ ACQ)
  apply noCommon q z
  intro x y t
  simp only [aeval_def,← eval_map,Pmap,map_one,map_zero] at w
  rw [linearNet q x y t]
  simp only [eval_add,eval_mul,w.1,w.2.1,w.2.2,mul_zero,add_zero]

theorem uniform : Uniform uniformCost := by
  intro i u S B pts
  rcases S.eq_empty_or_nonempty with e|⟨w,hw⟩
  · simp [e]
  have pos : 0 < B := lt_of_lt_of_le (Primitive.positive (pts w hw).1.1) (pts w hw).2
  let a := P (alpha i) (beta i) (gamma i) 1 0 0
  let b := P (alpha i) (beta i) (gamma i) 0 1 0
  let c := P (alpha i) (beta i) (gamma i) 0 0 1
  have sizes (n : Normal) (hn : n ∈ S) :
      |n.1| ≤ (B:ℤ) ∧ |n.2.1| ≤ (B:ℤ) ∧ |n.2.2| ≤ (B:ℤ) := by
    have t := (pts n hn).2
    simp only [ht,max_le_iff] at t
    simp only [← Int.natCast_natAbs,Int.ofNat_le]
    exact t
  have h : Rows a b c S Prod.fst (fun n => n.2.1) (fun n => n.2.2) B :=
    ⟨system u,actualFree u,GenericSeven.degreeBound _,GenericSeven.degreeBound _,
      GenericSeven.degreeBound _,fun _ _ _ _ x y z => Prod.ext x (Prod.ext y z),
      fun n hn => (pts n hn).1.1,fun n hn => (pts n hn).1.2,
      fun n hn => (sizes n hn).1,fun n hn => (sizes n hn).2.1,fun n hn => (sizes n hn).2.2⟩
  by_cases x : a.natDegree = 7
  · exact h.rotate.bound pos x
  by_cases y : b.natDegree = 7
  · exact h.rotate.rotate.bound pos y
  apply h.bound pos
  obtain ⟨l,m,n,e⟩ := full u
  rw [linearNet u] at e
  change (C l*a+C m*b+C n*c).natDegree = 7 at e
  have t := natDegree_add_le (C l*a+C m*b) (C n*c)
  have j := natDegree_add_le (C l*a) (C m*b)
  have := natDegree_C_mul_le l a
  have := natDegree_C_mul_le m b
  have := natDegree_C_mul_le n c
  have r := h.ha
  have s := h.hb
  have k := h.hc
  omega

theorem sharp :
    ∃ C H₀ : ℕ, 0 < C ∧ ∀ H ≥ H₀,
      H^5 ≤ C * (HalfMass.exceptions 7 H).card ∧
      (HalfMass.exceptions 7 H).card ≤ C * H^5 :=
  sharpOfUniform uniform
#print axioms uniform
#print axioms sharp
end
end TraceSeven.Projective
