import Bounds
namespace PhyLean.Reversible
open Polynomial IntermediateField
noncomputable section
set_option maxHeartbeats 1000000

private def RB (n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ p : ℚ[X], p.natDegree ≤ n ∧ ∀ s : ℝ, aeval s p = f 1 s

namespace RB
variable {f g : ℝ → ℝ → ℝ} {m n : ℕ}
private theorem add (a : RB n f) (b : RB n g) : RB n (fun x y => f x y + g x y) := by
  obtain ⟨p,h,i⟩ := a
  obtain ⟨q,l,r⟩ := b
  exact ⟨p+q,(natDegree_add_le p q).trans (max_le h l),fun t => by rw [map_add,i,r]⟩
private theorem sub (a : RB n f) (b : RB n g) : RB n (fun x y => f x y - g x y) := by
  obtain ⟨p,h,i⟩ := a
  obtain ⟨q,l,r⟩ := b
  exact ⟨p-q,(natDegree_sub_le p q).trans (max_le h l),fun t => by rw [map_sub,i,r]⟩
private theorem mul (a : RB m f) (b : RB n g) : RB (m+n) (fun x y => f x y * g x y) := by
  obtain ⟨p,h,i⟩ := a
  obtain ⟨q,l,r⟩ := b
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add h l),fun t => by rw [map_mul,i,r]⟩
private theorem con {c : ℝ} (h : c ∈ BaseQ) : RB 0 (fun _ _ => c) := by
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp h
  exact ⟨Polynomial.C q,by simp,fun t => by rw [aeval_C]⟩
private theorem fst : RB 1 (fun x _ => x) := ⟨1,by simp,by simp⟩
private theorem snd : RB 1 (fun _ y => y) := ⟨X,by simp,by simp⟩
end RB
open RB
variable (C : Reversible 3)
theorem rational_chart (r : C.RationalJoint) :
    ∃ p : ℚ[X], p.natDegree ≤ 7 ∧ ∀ s : ℝ, aeval s p = C.septic (C.direction 1 s) := by
  have m := C.rat_mass r
  change RB 7 (fun x y => C.septic (C.direction x y))
  have d (i : Fin 3) : RB 1 (fun x y => C.direction x y i) := by
    fin_cases i
    · exact RB.fst
    · exact RB.snd
    change RB 1 (fun x y => -(C.π 0*x+C.π 1*y)/C.π 2)
    rw [show (fun x y => -(C.π 0*x+C.π 1*y)/C.π 2) = (fun x y => (-1)*(C.π 0*x+C.π 1*y)*(C.π 2)⁻¹) by funext x y; ring]
    exact ((con (neg_mem (one_mem BaseQ))).mul (((con (m 0)).mul RB.fst).add ((con (m 1)).mul RB.snd))).mul (con (inv_mem (m 2)))
  have sq (i) : RB 2 (fun x y => C.direction x y i ^ 2) := by
    simp only [sq]; exact (d i).mul (d i)
  have V : RB 2 (fun x y => C.second (C.direction x y)) := by
    simp [second,mean,Fin.sum_univ_succ]
    exact ((con (m 0)).mul (sq 0)).add (((con (m 1)).mul (sq 1)).add ((con (m 2)).mul (sq 2)))
  have J : RB 3 (fun x y => C.third (C.direction x y)) := by
    have cube (i) : RB 3 (fun x y => C.direction x y i ^ 3) := by
      simp only [show (3:ℕ) = 2+1 from rfl, pow_succ _ 2]
      exact (sq i).mul (d i)
    simp [third,mean,Fin.sum_univ_succ]
    exact ((con (m 0)).mul (cube 0)).add (((con (m 1)).mul (cube 1)).add ((con (m 2)).mul (cube 2)))
  have T : RB 2 (fun x y => pairTerms (C.direction x y)) :=
    (((d 0).mul (d 1)).add ((d 0).mul (d 2))).add ((d 1).mul (d 2))
  have B (i) : RB 5 (fun x y => C.rhs5 (C.direction x y) i) :=
    (con (m i)).mul ((J.mul (V.sub (sq i))).add ((((con (ofNat_mem BaseQ 2)).mul V).mul (V.add T)).mul (d i)))
  have R (i) : RB 5 (fun x y => C.row5 (C.direction x y) i) :=
    ((con (r 0 i)).mul (B 1)).sub ((con (r 1 i)).mul (B 0))
  have E (i j k : Fin 3) := (con (m i)).mul
    ((((con (m j)).mul (sq j)).mul (R k)).sub (((con (m k)).mul (sq k)).mul (R j)))
  exact ((E 0 1 2).add (E 1 2 0)).add (E 2 0 1)

theorem slope_bound (r : C.RationalJoint) (h : ¬ C.H.PosSemidef) {s : ℝ}
    (e : C.septic (C.direction 1 s) = 0) : DegreeAtMost 7 s := by
  obtain ⟨p,d,u⟩ := C.rational_chart r
  apply bound_of_poly ((u s).trans e) _ d
  intro k
  have eq := C.chart_zero_iff.mp (fun t => by rw [← u,k,map_zero])
  have j : C.H = Matrix.vecMulVec C.π (star C.π) := by
    ext i j; simp [eq,Matrix.vecMulVec]
  exact h (j.symm ▸ Matrix.posSemidef_vecMulVec_self_star C.π)

end
end PhyLean.Reversible
