import AxisZoom
import AxisCover
import Rescale
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

theorem recoverPair {p : ℕ} {a b : ℤ} (h : (a:ZMod p) = b) :
    (p:ℤ)*(a/(p:ℤ)) + b%(p:ℤ) = a := by
  have e : a%(p:ℤ) = b%(p:ℤ) := (ZMod.intCast_eq_intCast_iff _ _ _).mp h
  rw [← e,add_comm,Int.emod_add_mul_ediv]

theorem patchFactors {g : Patch} {d : ℕ} (hp : g.1.Prime) (nz : g.2.2 ≠ 0)
    (h : LineBound g.2.2 d) :
    ∃ T : Finset Q2, T.card ≤ 2*d ∧ (∀ G ∈ T, Component G d) ∧
      ∀ u, onCurve g.1 g.2 u →
        ∃ G ∈ T, ratPair (shrink g.1 u).1 (shrink g.1 u).2 G = 0 := by
  by_cases has : ∃ v, onCurve g.1 g.2 v
  · obtain ⟨v,hv⟩ := has
    let x := v.1.1%(g.1:ℤ)
    let y := v.1.2%(g.1:ℤ)
    have pos : (g.1:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    obtain ⟨T,t,a,b⟩ := components (zoomNe pos x y nz) (zoomBound h _ _ _)
    refine ⟨T,t,a,fun u hu => b _ _ ?_⟩
    have r := hu.1.trans hv.1.symm
    have l := recoverPair (p := g.1) (a := u.1.1) (b := v.1.1)
      (congrArg (fun s => s.1.1) r)
    have j := recoverPair (p := g.1) (a := u.1.2) (b := v.1.2)
      (congrArg (fun s => s.1.2) r)
    rw [zoomEval]
    simp only [shrink,x,y,l,j]
    exact hu.2
  exact ⟨∅,by simp,by simp,fun u hu => (has ⟨u,hu⟩).elim⟩
#print axioms patchFactors
end
end HeightDet
