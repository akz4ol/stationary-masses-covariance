import Birational
import Mathlib.FieldTheory.AlgebraicClosure
open Polynomial
namespace Sectional
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra (T K) L]
  [IsScalarTower K (T K) L]

theorem recover {p q r : K[X]} (hp : p.natDegree = 7) (hq : q.natDegree ≤ 6)
    (hr : r.natDegree ≤ 6) (nq : q ≠ 0) (nr : r ≠ 0)
    (co : IsCoprime p q) (free : ¬ ∃ a, ratio r q = RatFunc.C a)
    (y : L) (u : aeval y p / aeval y q = algebraMap (T K) L (ratio p q))
    (v : aeval y r / aeval y q = algebraMap (T K) L (ratio r q)) :
    y = algebraMap (T K) L RatFunc.X := by
  let G := IsScalarTower.toAlgHom K (T K) L
  have hy : Transcendental K y := by
    intro ya
    have ev (s : K[X]) : aeval y s ∈ algebraicClosure K L := by
      let z : algebraicClosure K L := ⟨y, mem_algebraicClosure_iff.mpr ya⟩
      change aeval ((algebraicClosure K L).val z) s ∈ algebraicClosure K L
      rw [aeval_algHom_apply]
      exact (aeval z s).property
    apply (ratio r q).transcendental_of_ne_C free
    apply (isAlgebraic_algHom_iff G G.injective).mp
    change IsAlgebraic K (algebraMap (T K) L (ratio r q))
    rw [← v]
    exact mem_algebraicClosure_iff.mp (div_mem (ev r) (ev q))
  have nz := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (aeval y)
    (transcendental_iff_injective.mp hy)
  let F := RatFunc.liftAlgHom (aeval y) nz
  let E := (AlgHom.equalizer F G).toIntermediateField (by
    intro x hx
    rw [AlgHom.mem_equalizer] at hx ⊢
    rw [map_inv₀,map_inv₀,hx])
  have eq := birational hp hq hr nq nr co free E
    ((RatFunc.liftAlgHom_apply_div _ nz p q).trans u)
    ((RatFunc.liftAlgHom_apply_div _ nz r q).trans v)
  have mem : RatFunc.X ∈ E := by rw [eq]; trivial
  have e : F RatFunc.X = G RatFunc.X := mem
  have fx := RatFunc.liftAlgHom_apply_div _ nz X 1
  simp only [map_one, div_one, RatFunc.algebraMap_X, aeval_X] at fx
  exact fx.symm.trans e
end
end Sectional
