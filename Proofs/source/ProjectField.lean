import Adapt
import ProjectCount
open Polynomial Sectional IntermediateField Module
namespace TraceSeven.Projective
noncomputable section
set_option maxHeartbeats 2200000
variable {K : Type} [Field K] {a b c : K[X]}
structure Chart (a b c : K[X]) : Prop where
  top : c.natDegree = 7
  ha : a.natDegree ≤ 7
  hb : b.natDegree ≤ 7
  cop : IsCoprime a c
  free : ∀ x y z : K, C x*a+C y*b+C z*c=0 → x=0 ∧ y=0 ∧ z=0

theorem Chart.nc (h : Chart a b c) : c ≠ 0 := by
  intro e
  have t := h.top
  simp [e] at t

theorem Chart.na (h : Chart a b c) : a ≠ 0 := by
  intro e
  exact one_ne_zero (h.free 1 0 0 (by simp [e])).1

theorem Chart.trans (h : Chart a b c) : Transcendental K (ratio a c) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨x,hx⟩
  have e : a = C x*c := by
    apply injP
    rw [map_mul,RatFunc.algebraMap_C]
    exact (div_eq_iff (neP h.nc)).mp hx
  exact one_ne_zero (h.free 1 0 (-x) (by simp [e])).1

theorem Chart.rank (h : Chart a b c) : finrank K⟮ratio a c⟯ (T K) = 7 := by
  rw [ratioDegree h.na h.nc h.cop,h.top,max_eq_right h.ha]

theorem Chart.outside (h : Chart a b c) : ratio b c ∉ K⟮ratio a c⟯ := by
  intro t
  let E := K⟮ratio a c⟯
  obtain ⟨x,hx⟩ := eliminate h.top h.ha
  obtain ⟨y,hy⟩ := eliminate h.top h.hb
  have u : a-C x*c ≠ 0 := by
    intro e
    exact one_ne_zero (h.free 1 0 (-x) (by simpa [sub_eq_add_neg] using e)).1
  have v : b-C y*c ≠ 0 := by
    intro e
    exact one_ne_zero (h.free 0 1 (-y) (by simpa [sub_eq_add_neg] using e)).2.1
  have co : IsCoprime c (a-C x*c) := by
    obtain ⟨l,r,e⟩ := h.cop
    exact ⟨r+l*C x,l,by linear_combination e⟩
  have f : ¬ ∃ z, ratio (b-C y*c) (a-C x*c) = RatFunc.C z := by
    rintro ⟨z,e⟩
    have g : b-C y*c = C z*(a-C x*c) := by
      apply injP
      rw [map_mul,RatFunc.algebraMap_C]
      exact (div_eq_iff (neP u)).mp e
    exact one_ne_zero (h.free (-z) 1 (z*x-y) (by
      rw [map_neg,map_one,map_sub,map_mul]; linear_combination g)).2.1
  have mem (p : K[X]) (z : K) (m : ratio p c ∈ E) : ratio (p-C z*c) c ∈ E := by
    have e : ratio (p-C z*c) c = ratio p c - algebraMap K (T K) z := by
      rw [ratio,ratio,map_sub,map_mul,RatFunc.algebraMap_C,sub_div,mul_div_cancel_right₀ _ (neP h.nc)]
      rfl
    rw [e]
    exact sub_mem m (E.algebraMap_mem z)
  have l := mem a x (mem_adjoin_simple_self K _)
  have r := mem b y t
  have q : E = ⊤ := by
    apply birational h.top hx hy u v co f
    · rw [ratio,← inv_div]
      exact inv_mem l
    · have e : ratio (b-C y*c) (a-C x*c) = ratio (b-C y*c) c / ratio (a-C x*c) c :=
        (div_div_div_cancel_right₀ (neP h.nc) _ _).symm
      rw [e]; exact div_mem r l
  have d := finrank_eq_one_iff_eq_top.mpr q
  exact (by decide : (7:ℕ) ≠ 1) (h.rank.symm.trans d)
#print axioms Chart.outside
end
end TraceSeven.Projective
