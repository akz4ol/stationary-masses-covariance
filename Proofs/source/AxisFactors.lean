import AxisCoeff
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
def weight2 (F : Q2) := (exchange F).natDegree + F.natDegree

theorem weightPos {F : Q2} (nz : F ≠ 0) (nu : ¬IsUnit F) : 0 < weight2 F := by
  by_contra! t
  unfold weight2 at t
  have h : F = C (C ((F.coeff 0).coeff 0)) := by
    have b : (F.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero
      ((show Axes F 0 from ⟨by omega,by omega⟩).size 0)
    exact (eq_C_of_natDegree_eq_zero (show F.natDegree = 0 by omega)).trans
      (congrArg C (eq_C_of_natDegree_eq_zero b))
  have ne : (F.coeff 0).coeff 0 ≠ 0 := fun e => nz (h.trans (by rw [e,map_zero,map_zero]))
  apply nu
  rw [h]
  exact ((isUnit_iff_ne_zero.mpr ne).map C).map C

theorem weightMul {F G : Q2} (a : F ≠ 0) (b : G ≠ 0) :
    weight2 (F*G) = weight2 F + weight2 G := by
  have x : exchange F ≠ 0 := fun e => a (by rw [← exchTwice F,e,map_zero])
  have y : exchange G ≠ 0 := fun e => b (by rw [← exchTwice G,e,map_zero])
  simp only [weight2,map_mul,natDegree_mul x y,natDegree_mul a b]
  omega

theorem factorSet (F : Q2) (nz : F ≠ 0) :
    ∃ T : Finset Q2, T.card ≤ weight2 F ∧ (∀ G ∈ T, Irreducible G ∧ G ∣ F) ∧
      ∀ x y : ℤ, ratPair x y F = 0 → ∃ G ∈ T, ratPair x y G = 0 := by
  by_cases u : IsUnit F
  · exact ⟨∅,by simp,by simp,fun x y e => ((u.map (ratPair x y)).ne_zero e).elim⟩
  by_cases i : Irreducible F
  · exact ⟨{F},by rw [card_singleton]; exact weightPos nz u,by simp [i],fun x y e => ⟨F,by simp,e⟩⟩
  have f : ¬∀ A B, F = A*B → IsUnit A ∨ IsUnit B := fun h => i ⟨u,h⟩
  push Not at f
  obtain ⟨A,B,fac,ua,ub⟩ := f
  rw [fac] at nz ⊢
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
  have eq := weightMul a b
  have ef : weight2 F = weight2 A + weight2 B := by rw [fac,eq]
  have ha := weightPos a ua
  have hb := weightPos b ub
  obtain ⟨T,t,l,r⟩ := factorSet A a
  obtain ⟨U,v,m,s⟩ := factorSet B b
  refine ⟨T ∪ U,(card_union_le _ _).trans (by omega),?_,?_⟩
  · intro G h
    rcases mem_union.mp h with h|h
    · exact ⟨(l G h).1,dvd_mul_of_dvd_left (l G h).2 _⟩
    exact ⟨(m G h).1,dvd_mul_of_dvd_right (m G h).2 _⟩
  intro x y e
  rw [map_mul,mul_eq_zero] at e
  rcases e with e|e
  · obtain ⟨G,hg,w⟩ := r x y e
    exact ⟨G,mem_union_left _ hg,w⟩
  obtain ⟨G,hg,w⟩ := s x y e
  exact ⟨G,mem_union_right _ hg,w⟩
termination_by weight2 F
decreasing_by all_goals omega
end
end HeightDet
