import PathModel
open Polynomial Finset NormCount TraceSeven
namespace HeightDet.LiftWeight
noncomputable section
set_option maxHeartbeats 1800000
def expandArc (r : Patch) (w : Arc) : Arc :=
  let p := (r.1:ℤ)
  ⟨p*w.x+r.2.1.1.1.val,p*w.y+r.2.1.1.2.val,p*w.a,p*w.b,p*w.c,p*w.d⟩

theorem restore {r : Patch} (hp : r.1.Prime) {w : Arc} {j : ℤ} {u : Triple}
    (onR : onCurve r.1 r.2 u) (z : w.atZ j = shrink r.1 u) :
    (expandArc r w).atZ j = u.1 := by
  have : NeZero r.1 := ⟨hp.ne_zero⟩
  have a : (expandArc r w).atZ j =
      ((r.1:ℤ)*(w.atZ j).1+r.2.1.1.1.val,(r.1:ℤ)*(w.atZ j).2+r.2.1.1.2.val) := by
    apply Prod.ext <;> simp only [expandArc,Arc.atZ] <;> ring
  rw [a,z,← onR.1]
  simp only [shrink,bucket,residue,ZMod.val_intCast,add_comm (_ * _),Int.emod_add_mul_ediv]

theorem highOfSimple {U : Bi} {j z : ℤ} (h : (line U j).derivative.eval z ≠ 0) :
    (rationalize U).natDegree ≠ 0 := by
  rw [rationalMap]
  have inj : Function.Injective toQ :=
    Polynomial.map_injective _ (Int.cast_injective (α := ℚ))
  intro e
  have a : U.natDegree = 0 := by
    by_cases v : U = 0
    · simp [v]
    rwa [natDegree_map_of_leadingCoeff_ne_zero toQ
      ((map_ne_zero_iff _ inj).mpr (leadingCoeff_ne_zero.mpr v))] at e
  have q : (line U j).natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_map_le (f := evalRingHom j) (p := U)).trans a.le)
  apply h
  rw [eq_C_of_natDegree_eq_zero q,derivative_C,eval_zero]

theorem dataOf {P : Bi[X]} {w : Arc} {d : ℕ} (h : Admissible P d)
    {j z : ℤ} (p : (line (restrictP P w) j).derivative.eval z ≠ 0) :
    LiftData (restrictP P w) (2*d+2*d) :=
  ⟨highOfSimple p,restrictSize h w⟩
#print axioms dataOf
end
end HeightDet.LiftWeight
