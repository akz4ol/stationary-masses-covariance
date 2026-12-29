import LineOffsets
open Polynomial HeightDet HeightDet.LiftWeight NormCount FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
def vel (i : Idx) (x y : ℤ) := P (alpha i) (beta i) (gamma i)
  ((x:ℚ)*(i.1:ℚ)⁻¹) ((y:ℚ)*(i.1:ℚ)⁻¹) 0
def raw3 (A B D : ℚ[X]) : Q2 := (A.map C)*(C X)^2+(B.map C)*C X+D.map C
theorem paraCoord (x a b : ℤ) :
    HeightDet.inc (toQ (LiftWeight.coord x a b)) = jc x + J^2*jc a+J*jc b := by
  simp [toQ,LiftWeight.coord,jc,J,mul_comm]

theorem paraForm {a b c : ℚ} (h : Mass a b c) (u v t x y l m : ℚ) :
    let D := P a b c (u-a*b) (v-a*c) (t-b*c)
    let A := P a b c x y 0
    let B := P a b c l m 0
    GenericSeven.chart ![jc a,jc b,jc u+J^2*jc x+J*jc l,jc v+J^2*jc y+J*jc m,jc t] =
      (raw3 A B D).map HeightDet.inc := by
  dsimp only
  simp only [raw3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_map]
  change _ = (P a b c x y 0).map jc * (C J)^2 + (P a b c l m 0).map jc * C J +
    (P a b c (u-a*b) (v-a*c) (t-b*c)).map jc
  have q : GenericSeven.chart ![jc a,jc b,jc u+J^2*jc x+J*jc l,jc v+J^2*jc y+J*jc m,jc t] =
      P (jc a) (jc b) (jc c) (jc u+J^2*jc x+J*jc l-jc a*jc b)
        (jc v+J^2*jc y+J*jc m-jc a*jc c) (jc t-jc b*jc c) := by simp [P]
  rw [q,Pmap,Pmap,Pmap,linearNet (h.map jc),linearNet (h.map jc) (jc x),
    linearNet (h.map jc) (jc l),linearNet (h.map jc) (jc (u-a*b))]
  simp only [map_sub,map_mul,map_add,map_zero,map_pow]
  ring

theorem alongPara {i : Idx} (h : valid i) (w : Arc) :
    septic i w = (raw3 (vel i w.a w.c) (vel i w.b w.d)
      (original i (w.x,w.y))).map HeightDet.inc := by
  have u : Mass (alpha i) (beta i) (gamma i) := h.1
  let t := (i.1:ℚ)⁻¹
  rw [alongChart,paraCoord,paraCoord]
  have z (x a b : ℤ) : (jc x+J^2*jc a+J*jc b)*jc t =
      jc ((x:ℚ)*t)+J^2*jc ((a:ℚ)*t)+J*jc ((b:ℚ)*t) := by
    rw [map_mul,map_mul,map_mul]; ring
  rw [z,z]
  simpa only [original,vel,alpha,beta,div_eq_mul_inv,t] using
    paraForm u ((w.x:ℚ)*t) ((w.y:ℚ)*t) (i.2.2.2/(i.1:ℚ)) (w.a*t) (w.c*t) (w.b*t) (w.d*t)
#print axioms alongPara
end
end TraceSeven
