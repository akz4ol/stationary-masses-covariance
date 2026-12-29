import LineHeight
import LineDual
open Polynomial HeightDet HeightDet.LiftWeight NormCount Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
def planeHit (i : Idx) (v : Pair) (H : ℕ) :=
  ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ dualPoint i a b c ∧
    |a| ≤ 8*(H:ℤ)^3 ∧ |b| ≤ 8*(H:ℤ)^3 ∧ |c| ≤ 8*(H:ℤ)^3 ∧
    a*first i v + b*second i v + c*third i = 0

theorem lineHit {i : Idx} {v : Pair} {w : Arc} {r : Patch} {H : ℕ}
    (hi : i ∈ slices H) (pr : r.1.Prime)
    (a : w.a = 0) (c : w.c = 0) (nz : w.b ≠ 0 ∨ w.d ≠ 0)
    (x : |w.b| ≤ H) (y : |w.d| ≤ H) (l : |v.1| ≤ H) (m : |v.2| ≤ H)
    (d : (septic i (expandArc r w)).natDegree = 7) (f : fails i (expandArc r w))
    {j : ℤ} (t : (expandArc r w).atZ j = v) : planeHit i v H := by
  have di : i.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_product.mp (mem_filter.mp hi).1).1).1
  have h := (mem_filter.mp hi).2
  have ne := thirdNe h di
  obtain ⟨b,e,z⟩ := offsetSizes hi l m
  have bound {s q : ℤ} (hs : |s| ≤ H) (hq : |q| ≤ 4*(H:ℤ)^2) :
      |s*q| ≤ 4*(H:ℤ)^3 := by
    rw [abs_mul]
    exact (mul_le_mul hs hq (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have u : 4*(H:ℤ)^3 ≤ 8*(H:ℤ)^3 := by gcongr; norm_num
  refine ⟨_,_,_,?_,dualLine h di pr a c nz d f t,(bound y z).trans u,
    by rw [abs_neg]; exact (bound x z).trans u,?_,by ring⟩
  · exact nz.symm.imp (fun v => mul_ne_zero v ne) (fun v => neg_ne_zero.mpr (mul_ne_zero v ne))
  exact (abs_sub _ _).trans ((add_le_add (bound x e) (bound y b)).trans (by ring_nf; exact le_rfl))
#print axioms lineHit
end
end TraceSeven
