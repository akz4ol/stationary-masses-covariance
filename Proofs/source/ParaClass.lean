import ParaMap
import QuadPeriod
open Finset
namespace NormCount.Form
variable {f : Form} {p q z : Pair}
set_option maxHeartbeats 2200000

def label (f : Form) (z p : Pair) := part f.modulus (f.t z) (f.t p)
theorem labelDvd (k : f.det ≠ 0) (h : f.parabolic) (z p : Pair) :
    f.label z p ∈ f.modulus.natAbs.divisors := by
  rw [Nat.mem_divisors]
  exact ⟨Nat.gcd_dvd_left _ _,Int.natAbs_ne_zero.mpr (nz h k)⟩

theorem path (k : f.det ≠ 0) (h : f.parabolic) (hz : f.on z) (hp : f.on p) :
    ∃ w : Arc, w.regular ∧ ∀ q, f.on q → f.label z p = f.label z q →
      ∃ i : ℤ, w.atZ i = q := by
  let m := f.modulus
  let g : ℤ := f.label z p
  have nm := nz h k
  have ng : g ≠ 0 := by
    intro e
    have t : g ∣ f.modulus := Int.gcd_dvd_left _ _
    rw [e,zero_dvd_iff] at t
    exact nm t
  obtain ⟨r,nr,⟨gr,l,j⟩,div⟩ :=
    periodExists nm ng (-f.b) f.B f.a f.E (f.t p)
  obtain ⟨a,b,ha,hb⟩ := gain gr l
  obtain ⟨c,d,hc,hd⟩ := gain gr j
  let w : Arc := ⟨p.1,p.2,a,b,c,d⟩
  refine ⟨w,arcReg h k nr (z := f.t p) ha hb hc hd,fun q hq e => ?_⟩
  obtain ⟨i,hi⟩ := div _ (common e
    ⟨_,(coords h hp hz).1⟩ ⟨_,(coords h hq hz).1⟩
    ⟨_,(coords h hp hz).2⟩ ⟨_,(coords h hq hz).2⟩)
  have u := sub_eq_iff_eq_add.mp hi
  obtain ⟨x,y⟩ := coords h hq hp
  rw [hi,u] at x y
  refine ⟨i,Prod.ext ?_ ?_⟩
  · apply mul_left_cancel₀ nm
    change f.modulus * (p.1+a*i^2+b*i) = _
    linear_combination i^2*ha+i*hb+x
  apply mul_left_cancel₀ nm
  change f.modulus * (p.2+c*i^2+d*i) = _
  linear_combination i^2*hc+i*hd+y
#print axioms path
end NormCount.Form
