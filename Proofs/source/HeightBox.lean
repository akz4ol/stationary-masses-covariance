import Rays
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.FieldSimp
open Finset
namespace HeightCount
noncomputable section
abbrev Point := Fin 5 → ℚ
def S (d : ℕ) : Finset ℚ := (box d).image (fun i : ℕ => (i : ℚ)/d)
def layer (d : ℕ) := Fintype.piFinset (fun _ : Fin 5 => S d)
def points (H : ℕ) : Finset Point := (box H).biUnion layer

theorem S_size (d : ℕ) : (S d).card = d := by
  by_cases h : d = 0
  · simp [h,S,box]
  rw [S,card_image_of_injOn,box_card]
  intro i _ j _ e
  exact_mod_cast div_left_inj' (by exact_mod_cast h : (d:ℚ) ≠ 0) |>.mp e

theorem upper (H : ℕ) : (points H).card ≤ H^6 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ box H, H^5 := sum_le_sum fun d hd => by
      simp [layer,Fintype.card_piFinset,S_size]
      exact Nat.pow_le_pow_left (mem_Icc.mp hd).2 _
    _ = H^6 := by simp; ring

theorem mem_points {H : ℕ} {u : Point} :
    u ∈ points H ↔ ∃ d ∈ box H, ∀ i, ∃ a ∈ box d, (a:ℚ)/d = u i := by
  simp [points,layer,S,Fintype.mem_piFinset]

theorem enter {H d : ℕ} {u : Point} (hd : d ∈ box H)
    (z : ∀ i, 0 < u i ∧ u i ≤ 1) (a : ∀ i, ∃ b : ℤ, (b:ℚ) = u i * d) :
    u ∈ points H := by
  refine mem_points.mpr ⟨d,hd,fun i => ?_⟩
  obtain ⟨b,e⟩ := a i
  have pd : (0:ℚ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  have pb : 0 < b := by exact_mod_cast (e.symm ▸ mul_pos (z i).1 pd : (0:ℚ) < b)
  have ub : b ≤ (d:ℤ) := by
    have j : (b:ℚ) ≤ d := by rw [e]; exact mul_le_of_le_one_left pd.le (z i).2
    exact_mod_cast j
  refine ⟨b.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [div_eq_iff pd.ne',← e]
  exact_mod_cast (show (b.toNat:ℤ) = b by omega)

abbrev Param := MvPolynomial (Fin 5) ℚ
def vanish (p : Param) (u : Point) := MvPolynomial.eval u p = 0

theorem hypersurface {p : Param} (hp : p ≠ 0) (H : ℕ) :
    ((points H).filter (fun u => MvPolynomial.eval u p = 0)).card ≤ p.totalDegree * H^5 := by
  let t (d : ℕ) := (layer d).filter fun u => MvPolynomial.eval u p = 0
  have sub : (points H).filter (fun u => MvPolynomial.eval u p = 0) ⊆
      (box H).biUnion t := by
    intro u hu
    obtain ⟨e,z⟩ := mem_filter.mp hu
    obtain ⟨d,a,b⟩ := mem_biUnion.mp e
    exact mem_biUnion.mpr ⟨d,a,mem_filter.mpr ⟨b,z⟩⟩
  apply (card_le_card sub).trans
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ box H, p.totalDegree * H^4 := by
      apply sum_le_sum
      intro d hd
      have pd : 0 < d := (mem_Icc.mp hd).1
      have v := MvPolynomial.schwartz_zippel_totalDegree hp (S d)
      rw [S_size,div_le_div_iff₀ (by positivity) (by positivity),pow_succ,← mul_assoc] at v
      have z : (t d).card ≤ p.totalDegree*d^4 := by
        exact_mod_cast (le_of_mul_le_mul_right v (by positivity))
      exact z.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_Icc.mp hd).2 _))
    _ = _ := by simp; ring
end
end HeightCount
