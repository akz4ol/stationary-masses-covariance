import Clearing
import LocalGroup
import ValueTransfer
open Polynomial GenericSeven Module
namespace HilbertLocal
noncomputable section
set_option maxHeartbeats 3000000

theorem normalize {b : ℤ[X]} (d : b.natDegree = 7)
    {K : Type} [Field K] (f : ℤ →+* K) {p : K[X]}
    (e : b.map f = p) (deg : p.natDegree = 7) (m : p.Monic) :
    b.integralNormalization.map f = p := by
  have ne : f b.leadingCoeff ≠ 0 := by
    intro z
    have t := natDegree_map_lt' (f := f) (p := b) z (by omega)
    rw [e] at t
    omega
  rw [← integralNormalization_map f b ne,e]
  simpa [m.leadingCoeff] using integralNormalization_mul_C_leadingCoeff p

theorem full {u : Fin 5 → ℚ} (h : ∀ i, sat (C (u i)) (C (base i))) :
    (chart u).natDegree = 7 ∧ 5040 ≤ finrank ℚ (chart u).SplittingField := by
  obtain ⟨d,b,hd,_,e,r⟩ := liftChart h
  have r₁ : b.map (Int.castRingHom (ZMod 11)) = HilbertEleven.reduced := by
    rw [r _ (by decide : (143 : ZMod 11) = 0),maps]
    exact residue11
  have rd : (b.map (Int.castRingHom (ZMod 11))).natDegree = 7 := by rw [r₁,deg11]
  have nd : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have eq : b.natDegree = (chart u).natDegree := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) b,e,natDegree_C_mul nd]
  have db : b.natDegree = 7 :=
    le_antisymm (eq.trans_le (degreeBound _)) (rd.symm.trans_le natDegree_map_le)
  have nz : b ≠ 0 := by intro z; simp [z] at db
  refine ⟨eq.symm.trans db,?_⟩
  have a := normalize db _ r₁ deg11 monic11
  have c (K : Type) [Field K] [CharP K 13] (f : ℤ →+* K) :
      b.integralNormalization.map f = pattern K := by
    apply normalize db f _ deg13 monic13
    have z : (13 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 13
    have t : (143 : K) = 0 := by linear_combination 11*z
    rw [r K t f,maps,show f = Int.castRingHom K from Subsingleton.elim _ _]
    exact residue13
  have lower := order _ (monic_integralNormalization nz)
    (natDegree_integralNormalization.trans db) a c
  let L := (chart u).SplittingField
  have sp : ((b.integralNormalization.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L)).Splits := by
    have inj := IsFractionRing.injective ℤ ℚ
    have ne := (map_ne_zero_iff _ inj).mpr (leadingCoeff_ne_zero.mpr nz)
    have nz' := (Polynomial.map_injective _ inj).ne (show b ≠ 0 from nz)
    rw [Polynomial.map_zero] at nz'
    have nz'' := Polynomial.map_ne_zero (f := algebraMap ℚ L) nz'
    rw [← integralNormalization_map _ _ ne,
      ← integralNormalization_map _ _ ((map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr
        (leadingCoeff_ne_zero.mpr nz')),(scaledSplit nz''),e,Polynomial.map_mul,Polynomial.map_C]
    exact (Splits.C _).mul (SplittingField.splits _)
  let g := SplittingField.lift _ sp
  exact lower.trans (LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.injective)
#print axioms full
end
end HilbertLocal
