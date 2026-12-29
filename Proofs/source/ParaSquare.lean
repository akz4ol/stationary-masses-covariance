import ParaPrimitive
import CurveTotal
open Polynomial HeightDet NormCount Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
theorem swapBinary (a b c : ℚ[X]) : Bivariate.swap (raw3 a b c) = binary a b c := by
  rw [raw3,map_add,map_add,map_mul,map_mul,map_pow,Bivariate.swap_map_C,
    Bivariate.swap_X,Bivariate.swap_map_C,Bivariate.swap_map_C,binary]

theorem pathFactor {a b c : ℚ[X]} (p : primitive3 a b c) (n : a ≠ 0)
    (d : ((raw3 a b c).map HeightDet.inc).natDegree = 7)
    (r : ¬Irreducible ((raw3 a b c).map HeightDet.inc)) :
    ∃ x y u v : ℚ[X], a = x*u ∧ b = x*v+y*u ∧ c = y*v := by
  apply binarySplit p n
  intro h
  rw [← swapBinary,MulEquiv.irreducible_iff] at h
  have e : (raw3 a b c).natDegree ≠ 0 := by
    have l : 7 ≤ (raw3 a b c).natDegree := d ▸ natDegree_map_le (f := HeightDet.inc)
    omega
  exact r ((h.isPrimitive e).irreducible_iff_irreducible_map_fraction_map.mp h)

def squareDisc (a b c : ℚ[X]) := ∃ D : ℚ[X], D^2 = b^2-4*a*c

theorem paraSquare {i : Idx} (h : valid i) (p : i.1 ≠ 0) {w : Arc} (g : w.regular)
    (d : (septic i w).natDegree = 7) (r : ¬Irreducible (septic i w)) :
    squareDisc (vel i w.a w.c) (vel i w.b w.d) (original i (w.x,w.y)) := by
  rw [alongPara h] at d r
  obtain ⟨x,y,u,v,a,b,c⟩ := pathFactor (paraPrimitive h p g) (velNe h p g) d r
  exact ⟨x*v-y*u,by rw [a,b,c]; ring⟩

theorem paraNecessary {H : ℕ} {i : Idx} (hi : i ∈ slices H) {v : Pair}
    (e : v ∈ parabolas H i) :
    ∃ (w : Arc) (j : ℤ), w.regular ∧ w.atZ j = v ∧
      squareDisc (vel i w.a w.c) (vel i w.b w.d) (original i (w.x,w.y)) := by
  obtain ⟨m,h⟩ := mem_filter.mp hi
  have p := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp m).1).1
  obtain ⟨w,j,g,t,d,r⟩ := (mem_filter.mp e).2
  exact ⟨w,j,g,t,paraSquare h p g d r⟩
#print axioms paraNecessary
end
end TraceSeven
