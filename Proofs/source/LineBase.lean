import LineForm
open Polynomial HeightDet HeightDet.LiftWeight NormCount FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 1800000
variable {i : Idx} {w : Arc}
theorem lineBase (h : valid i) (p : i.1 ≠ 0) (a : w.a = 0) (c : w.c = 0)
    (nz : w.b ≠ 0 ∨ w.d ≠ 0)
    (d : (septic i w).natDegree = 7) (f : fails i w) :
    ∃ z : AlgebraicClosure ℚ, aeval z (normal i w.b w.d) = 0 ∧
      ∀ j : ℤ, aeval z (original i (w.atZ j)) = 0 := by
  have l : normal i w.b w.d ≠ 0 := by
    intro e
    obtain ⟨b,g,_⟩ := FixedMass.rank (show Mass (alpha i) (beta i) (gamma i) from h.1)
      w.b w.d 0 e
    rcases nz with n|n
    · exact n (by exact_mod_cast b)
    exact n (by exact_mod_cast g)
  have t : (i.1:ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast p)
  have k := f.resolve_left (not_not.mpr d)
  rw [alongLine h a c] at k d
  obtain ⟨z,r,s⟩ := pencilBase (mul_ne_zero (C_ne_zero.mpr t) l) d k
  have v : aeval z (normal i w.b w.d) = 0 := by
    rw [map_mul,aeval_C] at r
    exact (mul_eq_zero.mp r).resolve_left ((map_ne_zero_iff _ (algebraMap ℚ
      (AlgebraicClosure ℚ)).injective).mpr t)
  exact ⟨z,v,fun j => by rw [shiftBase h a c,map_add,map_mul,v,s,mul_zero,add_zero]⟩
#print axioms lineBase
end
end TraceSeven
