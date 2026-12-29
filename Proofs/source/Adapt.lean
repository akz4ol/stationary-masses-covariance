import Avoid
open Polynomial
namespace Sectional
noncomputable section
variable {K : Type} [Field K]
def span3 (p q r f : K[X]) :=
  ∃ a b c : K, f = C a * p + C b * q + C c * r
structure Net3 (p q r : K[X]) : Prop where
  free : ∀ a b c : K, C a * p + C b * q + C c * r = 0 → a = 0 ∧ b = 0 ∧ c = 0
  base : ∀ x, p.eval x = 0 → q.eval x = 0 → r.eval x ≠ 0

structure Adapted (p q r : K[X]) : Prop where
  top : p.natDegree = 7
  left : q.natDegree ≤ 6
  right : r.natDegree ≤ 6
  nq : q ≠ 0
  nr : r ≠ 0
  cop : IsCoprime p q
  free : ¬ ∃ a : K, r = C a * q

variable {p q r : K[X]}

theorem eliminate (hp : p.natDegree = 7) (hq : q.natDegree ≤ 7) :
    ∃ a : K, (q - C a * p).natDegree ≤ 6 := by
  have np : p ≠ 0 := by intro z; simp [z] at hp
  have nc := leadingCoeff_ne_zero.mpr np
  rw [leadingCoeff,hp] at nc
  let a := q.coeff 7 / p.coeff 7
  refine ⟨a,?_⟩
  have eq : (q - C a * p).coeff 7 = 0 := by
    rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ nc,sub_self]
  have d := natDegree_sub_le q (C a * p)
  have b := natDegree_C_mul_le a p
  by_contra! e
  have hd : (q - C a * p).natDegree = 7 := by omega
  have nz : q - C a * p ≠ 0 := by intro z; simp [z] at hd
  apply leadingCoeff_ne_zero.mpr nz
  rw [leadingCoeff,hd,eq]

theorem rotate3 (h : Net3 p q r) : Net3 q r p := by
  constructor
  · intro a b c e
    obtain ⟨i,j,k⟩ := h.free c a b (by convert e using 1; ring)
    exact ⟨j,k,i⟩
  · intro x u v w
    exact h.base x w u v

theorem shear (h : Net3 p q r) (a b t : K) :
    Net3 p (q - C a * p + C t * (r - C b * p)) (r - C b * p) := by
  constructor
  · intro l i k e
    obtain ⟨u,v,w⟩ := h.free (l-i*a-(i*t+k)*b) i (i*t+k) (by
      simp only [map_sub,map_add,map_mul]
      convert e using 1; ring)
    simp [v] at w
    simp [v,w] at u
    exact ⟨u,v,w⟩
  · intro x e f g
    simp [e] at g
    simp [e,g] at f
    exact h.base x e f g

theorem adaptTop [IsAlgClosed K] (h : Net3 p q r) (hp : p.natDegree = 7)
    (hq : q.natDegree ≤ 7) (hr : r.natDegree ≤ 7) :
    ∃ f g k, Adapted f g k ∧ span3 p q r f ∧ span3 p q r g ∧ span3 p q r k := by
  obtain ⟨a,ha⟩ := eliminate hp hq
  obtain ⟨b,hb⟩ := eliminate hp hr
  have np : p ≠ 0 := by intro z; simp [z] at hp
  have z := shear h a b 0
  rw [map_zero,zero_mul,add_zero] at z
  obtain ⟨t,ht⟩ := avoid np z.base
  let f := q - C a * p + C t * (r - C b * p)
  let g := r - C b * p
  have ind : Net3 p f g := shear h a b t
  refine ⟨p,f,g,⟨hp,?_,hb,?_,?_,ht,?_⟩,?_,?_,?_⟩
  · exact (natDegree_add_le _ _).trans (max_le ha ((natDegree_C_mul_le _ _).trans hb))
  · intro e
    exact one_ne_zero (ind.free 0 1 0 (by simp [e])).2.1
  · intro e
    exact one_ne_zero (ind.free 0 0 1 (by simp [e])).2.2
  · rintro ⟨c,e⟩
    exact one_ne_zero (ind.free 0 (-c) 1 (by rw [e]; simp)).2.2
  · exact ⟨1,0,0,by simp⟩
  · refine ⟨-a-t*b,1,t,?_⟩
    simp only [f,map_sub,map_neg,map_mul,map_one]; ring
  · refine ⟨-b,0,1,?_⟩
    simp only [g,map_neg,map_zero,map_one]; ring

theorem back {f : K[X]} (h : span3 q r p f) : span3 p q r f := by
  obtain ⟨a,b,c,rfl⟩ := h
  exact ⟨c,a,b,by ring⟩

theorem adapt [IsAlgClosed K] (h : Net3 p q r) (hp : p.natDegree ≤ 7)
    (hq : q.natDegree ≤ 7) (hr : r.natDegree ≤ 7)
    (full : ∃ f, span3 p q r f ∧ f.natDegree = 7) :
    ∃ f g k, Adapted f g k ∧ span3 p q r f ∧ span3 p q r g ∧ span3 p q r k := by
  by_cases a : p.natDegree = 7
  · exact adaptTop h a hq hr
  by_cases b : q.natDegree = 7
  · obtain ⟨f,g,k,u,v,w,z⟩ := adaptTop (rotate3 h) b hr hp
    exact ⟨f,g,k,u,back v,back w,back z⟩
  by_cases c : r.natDegree = 7
  · obtain ⟨f,g,k,u,v,w,z⟩ := adaptTop (rotate3 (rotate3 h)) c hp hq
    exact ⟨f,g,k,u,back (back v),back (back w),back (back z)⟩
  obtain ⟨f,⟨x,y,z,rfl⟩,e⟩ := full
  have d := natDegree_add_le (C x * p + C y * q) (C z * r)
  have m := natDegree_add_le (C x * p) (C y * q)
  have := natDegree_C_mul_le x p
  have := natDegree_C_mul_le y q
  have := natDegree_C_mul_le z r
  omega
end
end Sectional
