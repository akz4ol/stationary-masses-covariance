import PlaneCount
open Finset
namespace TraceSeven.Lattice
abbrev Normal := ℤ × ℤ × ℤ
def ht (n : Normal) := max n.1.natAbs (max n.2.1.natAbs n.2.2.natAbs)
def prim (n : Normal) := Primitive n.1 n.2.1 n.2.2
theorem Primitive.positive {a b c : ℤ} (h : Primitive a b c) : 0 < ht (a,b,c) := by
  by_contra! n
  simp [ht] at n
  obtain ⟨u,v,w,t⟩ := h
  simp [n.1,n.2.1,n.2.2] at t
theorem decompose (a b c : ℤ) (nz : a ≠ 0 ∨ b ≠ 0) :
    ∃ g x y z : ℤ, g ≠ 0 ∧ a = g*x ∧ b = g*y ∧ c = g*z ∧ Primitive x y z := by
  let d : ℤ := Int.gcd a b
  let g : ℤ := Int.gcd d c
  have l : g ∣ d := Int.gcd_dvd_left _ _
  have i : g ∣ a := l.trans (Int.gcd_dvd_left a b)
  have j : g ∣ b := l.trans (Int.gcd_dvd_right a b)
  have ng : g ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at i j
    exact nz.elim (· i) (· j)
  obtain ⟨x,hx⟩ := i
  obtain ⟨y,hy⟩ := j
  obtain ⟨z,hz⟩ := (show g ∣ c from Int.gcd_dvd_right _ _)
  refine ⟨g,x,y,z,ng,hx,hy,hz,Int.gcdA a b * Int.gcdA d c,
    Int.gcdB a b * Int.gcdA d c,Int.gcdB d c,?_⟩
  apply mul_left_cancel₀ ng
  have t : g = d * Int.gcdA d c + c * Int.gcdB d c := Int.gcd_eq_gcd_ab d c
  have e : d = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  linear_combination -t-Int.gcdA d c*e-Int.gcdA a b*Int.gcdA d c*hx-
    Int.gcdB a b*Int.gcdA d c*hy-Int.gcdB d c*hz
#print axioms decompose
end TraceSeven.Lattice
