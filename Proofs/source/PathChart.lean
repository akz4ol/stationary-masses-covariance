import PathSupport
open Polynomial HeightDet HeightDet.LiftWeight NormCount FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
abbrev jc : ℚ →+* JField := HeightDet.inc.comp C
def J := HeightDet.inc (X : ℚ[X])
theorem alongChart (i : Idx) (w : Arc) :
    let a := i.2.1/(i.1:ℚ)
    let b := i.2.2.1/(i.1:ℚ)
    let t := i.2.2.2/(i.1:ℚ)
    let s := (i.1:ℚ)⁻¹
    septic i w = GenericSeven.chart ![jc a,jc b,
      HeightDet.inc (toQ (LiftWeight.coord w.x w.a w.b))*jc s,
      HeightDet.inc (toQ (LiftWeight.coord w.y w.c w.d))*jc s,jc t] := by
  let x := HeightDet.inc (toQ (LiftWeight.coord w.x w.a w.b))
  let y := HeightDet.inc (toQ (LiftWeight.coord w.y w.c w.d))
  have h : along w = eval₂RingHom (eval₂RingHom jc x) y := by
    apply pairExt
    · rw [along,RingHom.comp_apply,plugX,coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_X]
    rw [along,RingHom.comp_apply,plugY,coe_eval₂RingHom,eval₂_X]
  rw [septic,pathMap,h,proj]
  exact restrictChart jc _ _ _ _ _ _

theorem linCoord (x b : ℤ) :
    HeightDet.inc (toQ (LiftWeight.coord x 0 b)) = jc x + J*jc b := by
  simp [toQ,LiftWeight.coord,jc,J,mul_comm]

theorem pencilForm {a b c : ℚ} (h : Mass a b c) (u v t x y : ℚ) :
    let B := P a b c (u-a*b) (v-a*c) (t-b*c)
    let D := P a b c x y 0
    GenericSeven.chart ![jc a,jc b,jc u+J*jc x,jc v+J*jc y,jc t] =
      ((D.map C)*C X+B.map C).map HeightDet.inc := by
  dsimp only
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_map,Polynomial.map_map]
  change _ = (P a b c x y 0).map jc * C J +
    (P a b c (u-a*b) (v-a*c) (t-b*c)).map jc
  have q : GenericSeven.chart ![jc a,jc b,jc u+J*jc x,jc v+J*jc y,jc t] =
      P (jc a) (jc b) (jc c) (jc u+J*jc x-jc a*jc b) (jc v+J*jc y-jc a*jc c)
        (jc t-jc b*jc c) := by simp [P]
  rw [q,Pmap,Pmap,linearNet (h.map jc),linearNet (h.map jc) (jc x),
    linearNet (h.map jc) (jc (u-a*b))]
  simp only [map_sub,map_mul,map_add,map_zero]
  ring
#print axioms pencilForm
end
end TraceSeven
