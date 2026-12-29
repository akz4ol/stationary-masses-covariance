import GridLift
import LocalCurve
open Polynomial HeightDet GenericSeven FixedMass
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2000000
def plane (d a b n : ℕ) : Grid →+* Bi :=
  MvPolynomial.eval₂Hom (Int.castRingHom Bi)
    (fun i => Option.elim i (d:Bi) (![a,b,C X,X,n] : Fin 5 → Bi))
def axis (a b n : ℕ) : Fin 5 → Q2 := ![a,b,C X,X,n]
def proj (d a b n : ℕ) := slice (a/d) (b/d) (n/d) (d:ℚ)⁻¹

theorem planeMap (d a b n : ℕ) :
    rationalize.comp (plane d a b n) = subGrid d (axis a b n) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [plane,subGrid]
  intro i
  cases i with
  | none => simp [plane,subGrid]
  | some i =>
    fin_cases i <;> simp [plane,subGrid,axis,rationalize,bindX,bindY]

theorem paramMap (d a b n : ℕ) : param d (axis a b n) = proj d a b n := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [param,proj,slice]
  intro i
  fin_cases i <;> simp [param,proj,slice,axis,div_eq_mul_inv]

variable {k d a b n : ℕ} {g : Grid[X]}
theorem planeEq (h : GridModel (family k) g) (hd : d ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ a b n, rat (g.map (plane d a b n)) =
      ((family k).map (proj d a b n)).scaleRoots (q t) := by
  obtain ⟨t,ht,e⟩ := h.2 d hd
  refine ⟨t,ht,fun a b n => ?_⟩
  rw [rat,Polynomial.map_map,planeMap,e,paramMap]

theorem planeIrr (h : GridModel (family k) g) (hd : d ≠ 0)
    {c : ℚ} (u : Mass (a/(d:ℚ)) (b/(d:ℚ)) c) (hn : n/(d:ℚ) ≠ b/(d:ℚ)*c)
    (small : k ≤ 3) : Irreducible ((rat (g.map (plane d a b n))).map keyMap) := by
  obtain ⟨t,ht,e⟩ := planeEq h hd
  rw [e,map_scaleRoots _ _ _ (by rw [((famMon k).map _).leadingCoeff,map_one]; exact one_ne_zero)]
  apply scaleIrred
  · exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (by simp [q,ht])
  exact sliceIrred u hn (inv_ne_zero (by exact_mod_cast hd)) small

theorem planeDegree (h : GridModel (family k) g) (hd : d ≠ 0) :
    (rat (g.map (plane d a b n))).natDegree = Nat.choose 7 k := by
  obtain ⟨_,_,e⟩ := planeEq h hd
  rw [e,natDegree_scaleRoots,(famMon k).natDegree_map,famDegree]
#print axioms planeIrr
end
end TraceSeven
