import ContactAxis
import ContactForm
open Polynomial NormCount Finset
namespace TraceSeven.Contact
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {i : Idx} {w : Arc} {H : ℕ}
def incident (i : Idx) (t : Axis) (q : Code) (p : Pair) :=
  onCurve q (left t (Xc i p.1) (Yc i p.2)) (right t (Xc i p.1) (Yc i p.2)) (Zc i)
def hasCode (i : Idx) (t : Axis) (q : Code) :=
  ∃ D, solves (lead (U i) (V i) t) (side (U i) (V i) t) (W i) D q

theorem atCoords (i : Idx) (t : Axis) (w : Arc) (j : ℤ) :
    ∀ f ∈ ([left,right] : List (Axis → ℚ → ℚ → ℚ)),
    f t (Xc i (w.atZ j).1) (Yc i (w.atZ j).2) =
      f t (speed i w.a) (speed i w.c)*(j:ℚ)^2+
      f t (speed i w.b) (speed i w.d)*(j:ℚ)+f t (Xc i w.x) (Yc i w.y) := by
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl <;> cases t <;>
    simp only [left,right,Xc,Yc,speed,Arc.atZ,Int.cast_add,Int.cast_mul,Int.cast_pow,div_eq_mul_inv] <;>
    ring

theorem pathCode (h : valid i) (p : i.1 ≠ 0) (g : w.regular)
    (e : squareDisc (vel i w.a w.c) (vel i w.b w.d) (original i (w.x,w.y))) :
    ∃ t q, hasCode i t q ∧ ∀ j, incident i t q (w.atZ j) := by
  have n : (i.1:ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast p)
  have l : speed i w.a*speed i w.d-speed i w.b*speed i w.c ≠ 0 := by
    have v : (w.a:ℚ)*w.d-(w.b:ℚ)*w.c ≠ 0 := by
      exact_mod_cast (show w.a*w.d-w.b*w.c ≠ 0 from g)
    unfold speed
    convert mul_ne_zero v (pow_ne_zero 2 n) using 1
    ring
  obtain ⟨t,x,y,z⟩ := axisExists l
  change squareDisc _ _ (row i (Xc i w.x) (Yc i w.y) (Zc i)) at e
  rw [velAxis h t,velAxis h t,rowAxis h t,y,map_zero,zero_mul,add_zero] at e
  obtain ⟨D,s⟩ := rescale x z (show Zc i ≠ 0 from sub_ne_zero.mpr h.2) e
  refine ⟨t,_,⟨D,s⟩,fun j => ?_⟩
  rw [incident,atCoords i t w j left (by simp),atCoords i t w j right (by simp),y,
    zero_mul,zero_add]
  exact through _ _ _ _ _ _ _ z

theorem covered {v : Pair} (hi : i ∈ slices H) (e : v ∈ parabolas H i) :
    ∃ t q, hasCode i t q ∧ incident i t q v := by
  obtain ⟨w,j,g,rfl,s⟩ := paraNecessary hi e
  obtain ⟨m,h⟩ := mem_filter.mp hi
  have p := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp m).1).1
  obtain ⟨t,q,b,o⟩ := pathCode h p g s
  exact ⟨t,q,b,o j⟩
#print axioms covered
end
end TraceSeven.Contact
