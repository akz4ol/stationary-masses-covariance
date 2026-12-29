import LineOffsets
open Polynomial HeightDet HeightDet.LiftWeight NormCount FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2000000
def localMap (i : Idx) (w : Arc) : GenericSeven.A →+* ℚ[X] :=
  (plug (toQ (LiftWeight.coord w.x w.a w.b)) (toQ (LiftWeight.coord w.y w.c w.d))).comp
    (proj i.1 i.2.1 i.2.2.1 i.2.2.2)
theorem atIndex (i : Idx) (w : Arc) (j : ℤ) :
    (GenericSeven.universal.map (localMap i w)).map (evalRingHom (j:ℚ)) =
      original i (w.atZ j) := by
  rw [Polynomial.map_map]
  let x := ((w.atZ j).1:ℚ)
  let y := ((w.atZ j).2:ℚ)
  have h : (evalRingHom (j:ℚ)).comp
      (plug (toQ (LiftWeight.coord w.x w.a w.b)) (toQ (LiftWeight.coord w.y w.c w.d))) =
      eval₂RingHom (eval₂RingHom (RingHom.id ℚ) x) y := by
    apply pairExt
    · rw [RingHom.comp_apply,plugX,coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_X]
      simp [x,Arc.atZ,toQ,LiftWeight.coord]
    rw [RingHom.comp_apply,plugY,coe_eval₂RingHom,eval₂_X]
    simp [y,Arc.atZ,toQ,LiftWeight.coord]
  rw [localMap,← RingHom.comp_assoc,h,proj,restrictChart]
  simp [original,P,x,y,alpha,beta,div_eq_mul_inv]

theorem drops {i : Idx} {w : Arc} (h : (septic i w).natDegree ≠ 7) (j : ℤ) :
    (original i (w.atZ j)).coeff 7 = 0 := by
  let U := GenericSeven.universal.map (localMap i w)
  have e : U.map HeightDet.inc = septic i w := by
    unfold U
    rw [Polynomial.map_map]
    rfl
  have l : (septic i w).natDegree ≤ 7 := by
    rw [septic]
    exact natDegree_map_le.trans HeightCount.dU.le
  have z := coeff_eq_zero_of_natDegree_lt (show (septic i w).natDegree < 7 by omega)
  rw [← e,coeff_map] at z
  have v := (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] JField)).mp z
  rw [← atIndex,coeff_map]
  change (evalRingHom (j:ℚ)) (U.coeff 7) = 0
  rw [v,map_zero]
#print axioms drops
end
end TraceSeven
