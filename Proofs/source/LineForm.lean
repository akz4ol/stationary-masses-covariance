import PathChart
import PathPencil
open Polynomial HeightDet HeightDet.LiftWeight NormCount FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
def alpha (i : Idx) := i.2.1/(i.1:ℚ)
def beta (i : Idx) := i.2.2.1/(i.1:ℚ)
def gamma (i : Idx) := 1-alpha i-beta i
def normal (i : Idx) (x y : ℤ) := P (alpha i) (beta i) (gamma i) x y 0
def original (i : Idx) (v : Pair) :=
  P (alpha i) (beta i) (gamma i) (v.1/(i.1:ℚ)-alpha i*beta i)
    (v.2/(i.1:ℚ)-alpha i*gamma i) (i.2.2.2/(i.1:ℚ)-beta i*gamma i)

theorem alongLine {i : Idx} (h : valid i) {w : Arc} (a : w.a = 0) (c : w.c = 0) :
    septic i w = (pencil (C (i.1:ℚ)⁻¹ * normal i w.b w.d)
      (original i (w.x,w.y))).map HeightDet.inc := by
  have u : Mass (alpha i) (beta i) (gamma i) := h.1
  let t := (i.1:ℚ)⁻¹
  have z : C t * normal i w.b w.d =
      P (alpha i) (beta i) (gamma i) (w.b*t) (w.d*t) 0 := by
    rw [normal,linearNet u,linearNet u (w.b*t)]
    simp only [map_mul,map_zero]
    ring
  rw [alongChart,a,c,linCoord,linCoord,z]
  have z' (x b : ℤ) : (jc x+J*jc b)*jc t = jc ((x:ℚ)*t)+J*jc ((b:ℚ)*t) := by
    rw [map_mul,map_mul]; ring
  rw [z',z']
  simpa only [original,alpha,beta,div_eq_mul_inv,pencil,t] using
    pencilForm u ((w.x:ℚ)*t) ((w.y:ℚ)*t) (i.2.2.2/(i.1:ℚ)) (w.b*t) (w.d*t)

theorem shiftBase {i : Idx} (h : valid i) {w : Arc} (a : w.a = 0) (c : w.c = 0)
    (j : ℤ) :
    original i (w.atZ j) = original i (w.x,w.y) +
      C ((j:ℚ)/(i.1:ℚ))*normal i w.b w.d := by
  have u : Mass (alpha i) (beta i) (gamma i) := h.1
  simp only [original,normal,Arc.atZ,a,c,zero_mul,add_zero,Int.cast_add,Int.cast_mul]
  rw [linearNet u,linearNet u ((w.x:ℚ)/i.1-alpha i*beta i),linearNet u w.b]
  simp only [div_eq_mul_inv,map_sub,map_mul,map_add,map_zero]
  ring
#print axioms alongLine
#print axioms shiftBase
end
end TraceSeven
