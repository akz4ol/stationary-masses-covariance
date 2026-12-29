import ParaMap
import LineMany
open HeightDet
namespace NormCount
variable {l : Straight} {n : ℕ}

theorem directionGen (l : Straight) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ x y : ℤ, l.a*x+l.b*y = 0 →
      ∃ j : ℤ, x = u*j ∧ y = v*j := by
  have pos : 0 < Int.gcd l.a l.b := by
    by_contra! e
    have z := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
    exact l.nonzero.elim (fun a => a z.1) (fun b => b z.2)
  obtain ⟨a,b,c,x,y⟩ := Int.exists_gcd_one pos
  have w := Int.gcd_eq_gcd_ab a b
  rw [c,Nat.cast_one] at w
  refine ⟨b,-a,?_,fun i j e => ?_⟩
  · by_contra! z
    simp only [neg_eq_zero] at z
    simp [z.1,z.2] at w
  have t : a*i+b*j = 0 := by
    have r := congrArg₂ (fun u v : ℤ => u*i+v*j) x y
    replace e := r.symm.trans e
    apply mul_left_cancel₀ (by omega : (Int.gcd l.a l.b:ℤ) ≠ 0)
    rw [mul_zero]
    linear_combination e
  refine ⟨Int.gcdB a b*i - Int.gcdA a b*j,?_,?_⟩
  · linear_combination i*w + Int.gcdA a b*t
  linear_combination j*w + Int.gcdB a b*t

theorem dirBounds {u v j x y : ℤ} (w : x ≠ 0 ∨ y ≠ 0)
    (hx : |x| < (n:ℤ)^7) (hy : |y| < (n:ℤ)^7) (a : x = u*j) (b : y = v*j) :
    |u| < (n:ℤ)^7 ∧ |v| < (n:ℤ)^7 := by
  have nz : j ≠ 0 := by intro h; simp [h] at a b; tauto
  have p := abs_pos.mpr nz
  rw [a,abs_mul] at hx
  rw [b,abs_mul] at hy
  exact ⟨lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) (by omega)) hx,
    lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) (by omega)) hy⟩

theorem shortLine (h : shortVec n l.a l.b) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ |u| < (n:ℤ)^7 ∧ |v| < (n:ℤ)^7 ∧
      ∀ p q : Pair, l.on p → l.on q → ∃ j : ℤ, q.1 = p.1+u*j ∧ q.2 = p.2+v*j := by
  obtain ⟨u,v,k,w⟩ := directionGen l
  obtain ⟨x,y,z,a,b,e⟩ := h
  obtain ⟨j,r,s⟩ := w x y (by exact_mod_cast e)
  have d := dirBounds z a b r s
  refine ⟨u,v,k,d.1,d.2,fun p q hp hq => ?_⟩
  unfold Straight.on at hp hq
  obtain ⟨i,m,t⟩ := w (q.1-p.1) (q.2-p.2) (by linear_combination hq-hp)
  exact ⟨i,by omega,by omega⟩
end NormCount
