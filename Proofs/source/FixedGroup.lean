import Combo
import Actual
open Polynomial Module
namespace Sectional
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem netSize {u v w : K[X]} (h : Net3 u v w) (hu : u.natDegree ≤ 7)
    (hv : v.natDegree ≤ 7) (hw : w.natDegree ≤ 7)
    (full : ∃ f, span3 u v w f ∧ f.natDegree = 7) :
    5040 ≤ finrank (Fr K) (gen (combo u v w)).SplittingField := by
  obtain ⟨p,q,r,g,a,b,c⟩ := adapt h hu hv hw full
  let L := AlgebraicClosure (T K)
  obtain ⟨D,i,s,x,y,z,e⟩ := existsPencil L g a b c
  apply descendSize i
  let f : R (SevenPencil.T L) →ₐ[SevenPencil.T L] SevenPencil.T L :=
    MvPolynomial.aeval ![x,y,z]
  refine specialize _ (natDegree_map_le.trans (comboDegree hu hv hw))
    f s (SevenPencil.p D) (SevenPencil.pd D) ?_ (SevenPencil.lineDegree D)
  have m := comboMap u v w i x y z
  dsimp only at m
  unfold f
  rw [m,e]
  simp only [map_add,taylor_mul,taylor_C]
end Sectional
namespace FixedMass
open Sectional GenericSeven
noncomputable section
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {a b c : K}
def fixed (a b c : K) := gen (combo (P a b c 1 0 0) (P a b c 0 1 0) (P a b c 0 0 1))

theorem fixedSize (u : Mass a b c) :
    5040 ≤ finrank (Fr K) (fixed a b c).SplittingField := by
  obtain ⟨x,y,z,d⟩ := full u
  exact netSize (system u) (degreeBound _) (degreeBound _) (degreeBound _)
    ⟨P a b c x y z,⟨x,y,z,linearNet u x y z⟩,d⟩

theorem geometric (u : Mass a b c) :
    Irreducible (fixed a b c) ∧ Nonempty ((fixed a b c).Gal ≃* Equiv.Perm (Fin 7)) := by
  have d : (fixed a b c).natDegree ≤ 7 := natDegree_map_le.trans
    (comboDegree (degreeBound _) (degreeBound _) (degreeBound _))
  exact ⟨GenericSeven.irreducible _ d (fixedSize u),(maximal _ d (fixedSize u)).1⟩
#print axioms geometric
end
end FixedMass
