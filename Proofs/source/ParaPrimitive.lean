import ParaSplit
import ParaChart
open Polynomial HeightDet NormCount FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2000000
variable {i : Idx} {w : Arc}
theorem regNe (g : w.regular) : w.a ≠ 0 ∨ w.c ≠ 0 := by
  by_contra! v
  exact g (by rw [v.1,v.2,zero_mul,mul_zero,sub_zero])

theorem velNe (h : valid i) (p : i.1 ≠ 0) (g : w.regular) : vel i w.a w.c ≠ 0 := by
  intro e
  have t : (i.1:ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast p)
  obtain ⟨a,b,_⟩ := FixedMass.rank (show Mass (alpha i) (beta i) (gamma i) from h.1)
    _ _ _ e
  exact (regNe g).elim (fun z => z (by exact_mod_cast (mul_eq_zero.mp a).resolve_right t))
    (fun z => z (by exact_mod_cast (mul_eq_zero.mp b).resolve_right t))

theorem velDot (h : valid i) (p : i.1 ≠ 0) {z : ACQ} {x y : ℤ}
    (e : aeval z (vel i x y) = 0) :
    (x:ACQ)*entry i z 1 0 0 + (y:ACQ)*entry i z 0 1 0 = 0 := by
  have t : entry i z ((x:ℚ)*(i.1:ℚ)⁻¹) ((y:ℚ)*(i.1:ℚ)⁻¹) 0 = 0 := e
  rw [netSum h] at t
  have n : algebraMap ℚ ACQ (i.1:ℚ)⁻¹ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ ACQ).injective).mpr (inv_ne_zero (by exact_mod_cast p))
  apply mul_left_cancel₀ n
  rw [mul_zero]
  rw [map_mul,map_mul,map_intCast,map_intCast,map_zero,zero_mul,add_zero] at t
  linear_combination t

theorem paraPrimitive (h : valid i) (p : i.1 ≠ 0) (g : w.regular) :
    primitive3 (vel i w.a w.c) (vel i w.b w.d) (original i (w.x,w.y)) := by
  intro z a b c
  have u := velDot h p a
  have v := velDot h p b
  have t : (w.a:ACQ)*w.d-(w.b:ACQ)*w.c ≠ 0 := by
    exact_mod_cast (show w.a*w.d-w.b*w.c ≠ 0 from g)
  have x : entry i z 1 0 0 = 0 := by
    apply mul_left_cancel₀ t
    linear_combination (w.d:ACQ)*u-(w.c:ACQ)*v
  have y : entry i z 0 1 0 = 0 := by
    apply mul_left_cancel₀ t
    linear_combination (w.a:ACQ)*v-(w.b:ACQ)*u
  change entry i z _ _ _ = 0 at c
  rw [netSum h,x,y,mul_zero,mul_zero,zero_add,zero_add] at c
  have l : entry i z 0 0 1 = 0 :=
    (mul_eq_zero.mp c).resolve_left ((map_ne_zero_iff _ (algebraMap ℚ ACQ).injective).mpr
      (sub_ne_zero.mpr h.2))
  exact (nonvanishing h z).elim (· x) (fun j => j.elim (· y) (· l))
#print axioms paraPrimitive
end
end TraceSeven
