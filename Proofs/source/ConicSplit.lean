import ConicSpecial
open Finset
namespace NormCount
structure Straight where
  a : ℤ
  b : ℤ
  c : ℤ
  nonzero : a ≠ 0 ∨ b ≠ 0

def Straight.on (l : Straight) (p : Pair) := l.a*p.1+l.b*p.2=l.c
def Form.parabolic (f : Form) := f.D = 0 ∧ f.L ≠ 0
namespace Form
variable {f : Form}
def horizontal (h : f.det ≠ 0) (m : ℤ) : Straight :=
  ⟨f.a,f.b,m-f.c,by
    by_contra! z
    exact h (by simp [det,z.1,z.2])⟩

theorem horizontalOn (h : f.det ≠ 0) (p : Pair) :
    (horizontal h (f.t p)).on p := by simp [horizontal,Straight.on,t]

def beam (h : f.det ≠ 0) (k l : ℤ) (hk : k ≠ 0) : Straight :=
  ⟨k*f.u-l*f.a,k*f.v-l*f.b,l*f.c,by
    by_contra! z
    apply mul_ne_zero hk h
    unfold det
    linear_combination f.a*z.2 - f.b*z.1⟩

def ray (h : f.det ≠ 0) (k l : ℤ) (hk : k ≠ 0) : Straight :=
  { beam h k l hk with c := l*f.c - (k/f.D)*f.L }

theorem rayOn (h : f.det ≠ 0) (d : f.D ≠ 0) (m l : ℤ) (hm : m ≠ 0)
    (p : Pair) (z : m*(f.D*f.y p + f.L) = l*f.t p) :
    (ray h (m*f.D) l (mul_ne_zero hm d)).on p := by
  simp only [ray,beam,Straight.on,Int.mul_ediv_cancel _ d]
  unfold t y at z
  linear_combination z

theorem split (h : f.det ≠ 0) (sp : f.special) (S : Finset Pair) (sn : S.Nonempty)
    (pts : ∀ p ∈ S, f.on p) :
    f.parabolic ∨ ∃ r s : Straight, ∀ p ∈ S, r.on p ∨ s.on p := by
  by_cases d : f.D = 0
  · by_cases l : f.L = 0
    · obtain ⟨q,hq⟩ := sn
      have eq (p) (hp : p ∈ S) : f.t p ^ 2 = f.K := by
        simpa [on,d,l] using pts p hp
      refine .inr ⟨horizontal h (f.t q),horizontal h (-f.t q),fun p hp => ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((eq p hp).trans (eq q hq).symm) with e|e
      · exact .inl (by rw [← e]; exact horizontalOn h p)
      exact .inr (by rw [← e]; exact horizontalOn h p)
    exact .inl ⟨d,l⟩
  have m := Or.resolve_left sp d
  have sqr (p) (hp : p ∈ S) : (f.D*f.y p + f.L)^2 = f.D*(f.t p)^2 := by
    have w := (liftNorm (pts p hp)).trans m
    simp only [norm,dot,lift] at w
    linear_combination w
  by_cases any : ∃ q ∈ S, f.t q ≠ 0
  · obtain ⟨q,hq,nq⟩ := any
    let l := f.D*f.y q+f.L
    have k := mul_ne_zero nq d
    refine .inr ⟨ray h _ l k,ray h _ (-l) k,fun p hp => ?_⟩
    have e : (f.t q * (f.D*f.y p + f.L))^2 = (l*f.t p)^2 := by
      rw [mul_pow,mul_pow,sqr p hp,show l^2 = _ from sqr q hq]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact .inl (rayOn h d _ _ nq _ e)
    exact .inr (rayOn h d _ _ nq _ (by rw [neg_mul]; exact e))
  push Not at any
  exact .inr ⟨horizontal h 0,horizontal h 0,fun p hp =>
    .inl (by rw [← any p hp]; exact horizontalOn h p)⟩
end Form
#print axioms Form.split
end NormCount
