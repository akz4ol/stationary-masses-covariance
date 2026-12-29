import AxisCover
import CriticalCost
open Polynomial Finset
namespace HeightDet.LiftWeight
noncomputable section
set_option maxHeartbeats 2400000

def marked (F : Q2) (k : ℕ) (x y : ℤ) :=
  ∃ G : Q2, Irreducible G ∧ G ∣ F ∧ 0 < G.natDegree ∧ G.natDegree < k ∧ ratPair x y G = 0

def clean (V : Q2) (k : ℕ) :=
  ∀ G : Q2, G ≠ 0 → G.natDegree < k → resultant V G ≠ 0

theorem cleanMul {U V : Q2} {k : ℕ} (u : U ≠ 0) (v : V ≠ 0) (p : clean U k) (q : clean V k) :
    clean (U*V) k := by
  intro G g d
  rw [natDegree_mul u v,resultant_mul_left _ _ _ _ le_rfl]
  exact mul_ne_zero (p _ g d) (q _ g d)

theorem cleanOne (k : ℕ) : clean 1 k := by
  intro G _ _
  simp

theorem peel (F : Q2) (k : ℕ) (nz : F ≠ 0) :
    ∃ V : Q2, V ∣ F ∧ clean V k ∧ ∀ x y : ℤ, ratPair x y F = 0 →
      ratPair x y F.derivative ≠ 0 → ¬marked F k x y → ratPair x y V = 0 := by
  by_cases unit : IsUnit F
  · exact ⟨1,one_dvd _,cleanOne k,fun x y e => ((unit.map (ratPair x y)).ne_zero e).elim⟩
  by_cases i : Irreducible F
  · by_cases z : F.natDegree = 0
    · refine ⟨1,one_dvd _,cleanOne k,fun x y _ ne => ?_⟩
      exact (ne (by rw [eq_C_of_natDegree_eq_zero z,derivative_C,map_zero])).elim
    by_cases b : F.natDegree < k
    · exact ⟨1,one_dvd _,cleanOne k,fun x y e _ no =>
        (no ⟨F,i,dvd_refl _,Nat.pos_of_ne_zero z,b,e⟩).elim⟩
    have irr : Irreducible (F.map inc) :=
      (i.isPrimitive z).irreducible_iff_irreducible_map_fraction_map.mp i
    exact ⟨F,dvd_refl _,fun _ g d => coprimeCut irr (d.trans_le (le_of_not_gt b)) g,
      fun _ _ e _ _ => e⟩
  have f : ¬∀ A B, F = A*B → IsUnit A ∨ IsUnit B := fun h => i ⟨unit,h⟩
  push Not at f
  obtain ⟨A,B,fac,ua,ub⟩ := f
  rw [fac] at nz ⊢
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
  have ef : weight2 F = weight2 A + weight2 B := by rw [fac,weightMul a b]
  have ha := weightPos a ua
  have hb := weightPos b ub
  obtain ⟨U,d,p,h⟩ := peel A k a
  obtain ⟨V,e,q,l⟩ := peel B k b
  refine ⟨U*V,mul_dvd_mul d e,cleanMul (ne_zero_of_dvd_ne_zero a d)
    (ne_zero_of_dvd_ne_zero b e) p q,?_⟩
  intro x y r s t
  rw [derivative_mul,map_add,map_mul,map_mul] at s
  rw [map_mul,mul_eq_zero] at r ⊢
  rcases r with r|r
  · left
    apply h x y r (fun z => s (by simp [r,z]))
    rintro ⟨G,g,o,j,i,w⟩
    exact t ⟨G,g,dvd_mul_of_dvd_left o _,j,i,w⟩
  right
  apply l x y r (fun z => s (by simp [r,z]))
  rintro ⟨G,g,o,j,i,w⟩
  exact t ⟨G,g,dvd_mul_of_dvd_right o _,j,i,w⟩
termination_by weight2 F
decreasing_by all_goals omega
#print axioms peel
end
end HeightDet.LiftWeight
