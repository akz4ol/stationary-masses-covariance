import TraceAction
open Polynomial Finset
namespace TraceSeven
noncomputable section
open scoped Classical
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem valueMoves {z : Seven → E} (h : Full F z) {s t : Finset Seven}
    (d : s.card = t.card) : ∃ σ : E ≃ₐ[F] E, σ (value z s) = value z t := by
  obtain ⟨g,hg⟩ := HalfMass.moveSet d
  obtain ⟨σ,a⟩ := h.permute g
  refine ⟨σ,?_⟩
  rw [← hg,value,value,sum_map,map_sum]
  exact sum_congr rfl fun i _ => a i

theorem traceIrred {z : Seven → E} (h : Full F z) {p : F[X]}
    (hf : p.map (algebraMap F E) = ∏ i, (X + C (z i))) {k : ℕ} (small : k ≤ 3) :
    Irreducible (equation k p) := by
  have nz : 0 < (subsets k).card := by rw [size]; exact Nat.choose_pos (by omega)
  obtain ⟨s,hs⟩ := card_pos.mp nz
  have ds := (member s k).mp hs
  have a : aeval (value z s) (equation k p) = 0 := by
    rw [aeval_def,← eval_map,eqMap]
    exact isRootEq hf s ds
  have i : IsIntegral F (value z s) := ⟨_,monicEq k p,a⟩
  let M := minpoly F (value z s)
  have m : M ≠ 0 := minpoly.ne_zero i
  have sub : (subsets k).image (value z) ⊆ (M.map (algebraMap F E)).roots.toFinset := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨σ,e⟩ := valueMoves h (ds.trans ((member _ _).mp ht).symm)
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (Polynomial.map_ne_zero m)).mpr
    rw [IsRoot.def,eval_map,← aeval_def,← e,aeval_algHom_apply]
    unfold M
    rw [minpoly.aeval,map_zero]
  have u := card_le_card sub
  rw [card_image_of_injOn,size] at u
  · have l := u.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    rw [natDegree_map,← degreeEq k p] at l
    have e : equation k p = M := eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic i) (monicEq k p) (minpoly.dvd _ _ a) l
    rw [e]
    exact minpoly.irreducible i
  · intro x hx y hy eq
    have dx := (member x k).mp hx
    exact separate h (dx.trans ((member y k).mp hy).symm) (dx.le.trans small) eq
end
end TraceSeven
