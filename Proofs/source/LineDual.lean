import LineOffsets
import PlaneNormal
open Polynomial HeightDet HeightDet.LiftWeight NormCount
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000
variable {i : Idx} {z : ACQ} {v : Pair} {w : Arc} {r : Patch}
theorem offsetDot (h : valid i) (p : i.1 ≠ 0)
    (e : aeval z (original i v) = 0) :
    (first i v:ACQ)*entry i z 1 0 0 + (second i v:ACQ)*entry i z 0 1 0 +
    (third i:ACQ)*entry i z 0 0 1 = 0 := by
  have l : entry i z (v.1/(i.1:ℚ)-alpha i*beta i)
      (v.2/(i.1:ℚ)-alpha i*gamma i) (i.2.2.2/(i.1:ℚ)-beta i*gamma i) = 0 := e
  rw [netSum h] at l
  have a (t : ℤ) : (t:ACQ) = algebraMap ℚ ACQ (t:ℚ) := by simp only [map_intCast]
  obtain ⟨f,g,q⟩ := offsetEq p v
  rw [a,a (second i v),a (third i),f,g,q,map_mul,map_mul,map_mul]
  linear_combination (algebraMap ℚ ACQ ((i.1:ℚ)^2))*l

theorem directionDot (h : valid i) (pr : r.1.Prime)
    (e : aeval z (normal i (expandArc r w).b (expandArc r w).d) = 0) :
    (w.b:ACQ)*entry i z 1 0 0 + (w.d:ACQ)*entry i z 0 1 0 = 0 := by
  have t : entry i z (↑((r.1:ℤ)*w.b)) (↑((r.1:ℤ)*w.d)) 0 = 0 := e
  rw [netSum h] at t
  simp only [map_mul,map_natCast,map_intCast,map_zero,zero_mul,add_zero,Int.cast_mul,Int.cast_natCast,mul_assoc,← mul_add] at t
  exact (mul_eq_zero.mp t).resolve_left (by exact_mod_cast pr.ne_zero)

def dualPoint (i : Idx) (a b c : ℤ) :=
  ∃ z s : ACQ, s ≠ 0 ∧ (a:ACQ) = s*entry i z 1 0 0 ∧
    (b:ACQ) = s*entry i z 0 1 0 ∧ (c:ACQ) = s*entry i z 0 0 1

theorem dualLine (h : valid i) (p : i.1 ≠ 0) (pr : r.1.Prime)
    (a : w.a = 0) (c : w.c = 0) (nz : w.b ≠ 0 ∨ w.d ≠ 0)
    (d : (septic i (expandArc r w)).natDegree = 7) (f : fails i (expandArc r w))
    {j : ℤ} (t : (expandArc r w).atZ j = v) :
    dualPoint i (w.d*third i) (-(w.b*third i)) (w.b*second i v-w.d*first i v) := by
  have m : (r.1:ℤ) ≠ 0 := by exact_mod_cast pr.ne_zero
  have q : (expandArc r w).b ≠ 0 ∨ (expandArc r w).d ≠ 0 :=
    nz.imp (mul_ne_zero m) (mul_ne_zero m)
  obtain ⟨z,e,g⟩ := lineBase h p (by simp [expandArc,a]) (by simp [expandArc,c]) q d f
  have o := g j
  rw [t] at o
  have l : (w.b:ACQ) ≠ 0 ∨ (w.d:ACQ) ≠ 0 := by exact_mod_cast nz
  refine ⟨z,?_⟩
  push_cast
  exact proportional l (by exact_mod_cast thirdNe h p) (nonvanishing h z)
    (directionDot h pr e) (offsetDot h p o)
#print axioms dualLine
end
end TraceSeven
