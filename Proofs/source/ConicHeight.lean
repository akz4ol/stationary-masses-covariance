import ConicForm
import NormUniform
namespace NormCount
open Finset
set_option maxHeartbeats 2400000
variable {n i j : ℕ} {x y : ℤ}
def size (n i : ℕ) (x : ℤ) := |x| ≤ (n:ℤ)^i
theorem size.up (a : size n i x) (hn : 2 ≤ n) (h : i ≤ j) : size n j x :=
  le_trans a (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ n) h)
theorem size.mul (a : size n i x) (b : size n j y) : size n (i+j) (x*y) := by
  rw [size,abs_mul,pow_add]
  exact mul_le_mul a b (abs_nonneg _) (by positivity)
theorem size.sq (a : size n i x) : size n (i+i) (x^2) := by rw [pow_two]; exact a.mul a
theorem size.add (a : size n i x) (b : size n j y) (hn : 2 ≤ n) :
    size n (max i j+1) (x+y) := by
  rw [size,pow_succ]
  apply (abs_add_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (by omega : (2:ℤ) ≤ n) (by positivity))
  rw [mul_two]
  exact add_le_add (a.up hn (le_max_left _ _)) (b.up hn (le_max_right _ _))
theorem size.sub (a : size n i x) (b : size n j y) (hn : 2 ≤ n) :
    size n (max i j+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add (show size n j (-y) by rw [size,abs_neg]; exact b) hn
theorem size.nat (a : size n i x) : x.natAbs ≤ n^i := by
  rw [size,← Int.natCast_natAbs] at a
  exact_mod_cast a

def bounded (f : Form) (n : ℕ) :=
  size n 300 f.a ∧ size n 300 f.b ∧ size n 300 f.c ∧ size n 300 f.u ∧
  size n 300 f.v ∧ size n 300 f.D ∧ size n 300 f.L ∧ size n 300 f.K

theorem smallForm {q : Co} (h : ∀ i, size n 133 (q i)) {s : ℤ} (hs : |s| ≤ 1)
    (hn : 720 ≤ n) : bounded (complete q s) n := by
  have u : 2 ≤ n := by omega
  have t : size n 0 s := by simpa [size] using hs
  have l : size n 1 2 := by simp [size]; omega
  have r : size n 1 4 := by simp [size]; omega
  have a : size n 135 (lead q s) := ((h 0).add ((h 1).mul t) u).add ((h 2).mul t.sq) u
  have b : size n 135 (mix q s) := (h 1).add ((l.mul (h 2)).mul t) u
  have d : size n 134 (shift q s) := (h 3).add ((h 4).mul t) u
  refine ⟨((l.mul a).sub (b.mul t) u).up u (by decide),b.up u (by decide),
    d.up u (by decide),?_,?_,(b.sq.sub ((r.mul a).mul (h 2)) u).up u (by decide),
    ((b.mul d).sub ((l.mul a).mul (h 4)) u).up u (by decide),
    (d.sq.sub ((r.mul a).mul (h 5)) u).up u (by decide)⟩
  · change size n 300 (-s)
    rw [size,abs_neg]; exact t.up u (by decide)
  exact (show size n 0 1 by simp [size]).up u (by decide)

theorem curveBound {f : Form} (hf : bounded f n) (hn : 2 ≤ n)
    (det : f.det ≠ 0) (reg : ¬f.special) (S : Finset Pair)
    (pts : ∀ p ∈ S, |p.1| ≤ (n:ℤ)^11 ∧ |p.2| ≤ (n:ℤ)^11 ∧ f.on p) :
    S.card ≤ cost 620 * n := by
  obtain ⟨a,b,c,u,v,d,l,k⟩ := hf
  obtain ⟨hd,hm⟩ := not_or.mp reg
  rw [← card_image_of_injective S (Form.liftInj det hd)]
  apply uniform hm hd (by omega) ((l.sq.sub (d.mul k) hn).up hn (by decide)).nat
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact Form.liftNorm (pts _ hx).2.2
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  have i : size n 11 x.1 := (pts _ hx).1
  have j : size n 11 x.2 := (pts _ hx).2.1
  have w := (u.mul i).add (v.mul j) hn
  exact ⟨(((d.mul w).add l hn).up hn (by decide)).nat,
    ((((a.mul i).add (b.mul j) hn).add c hn).up hn (by decide)).nat⟩
#print axioms curveBound
end NormCount
