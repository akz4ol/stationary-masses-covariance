import PlaneSum
open Polynomial Finset NormCount
namespace TraceSeven.Lattice
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
def belongs (i : Idx) (n : Normal) := prim n ∧ dualPoint i n.1 n.2.1 n.2.2
def touches (i : Idx) (v : Pair) (n : Normal) :=
  n.1*first i v+n.2.1*second i v+n.2.2*third i = 0
def Uniform (K : ℕ) := ∀ (i : Idx), FixedMass.Mass (alpha i) (beta i) (gamma i) →
  ∀ (S : Finset Normal) (B : ℕ), (∀ n ∈ S, belongs i n ∧ ht n ≤ B) → S.card^3 ≤ K*B

theorem primitiveHit {i : Idx} {v : Pair} {H : ℕ} (h : planeHit i v H) :
    ∃ n, belongs i n ∧ ht n ≤ 8*H^3 ∧ touches i v n := by
  obtain ⟨a,b,c,nz,⟨z,s,ns,e,f,t⟩,x,y,w,l⟩ := h
  obtain ⟨g,u,v',r,ng,hu,hv,hr,pr⟩ := decompose a b c nz
  have h₁ : (g:ACQ) ≠ 0 := by exact_mod_cast ng
  have scaled (i j : ℤ) (p : ACQ) (a : i = g*j) (b : (i:ACQ) = s*p) :
      (j:ACQ) = (s/g)*p := by
    rw [div_mul_eq_mul_div,eq_div_iff h₁,← b,a,Int.cast_mul,mul_comm]
  refine ⟨(u,v',r),⟨pr,z,s/g,div_ne_zero ns h₁,scaled _ _ _ hu e,scaled _ _ _ hv f,
    scaled _ _ _ hr t⟩,?_,?_⟩
  · have k (a b : ℤ) (e : a = g*b) (ha : |a| ≤ 8*(H:ℤ)^3) : b.natAbs ≤ 8*H^3 := by
      have j : |b| ≤ |a| := by
        rw [e,abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) (by have := abs_pos.mpr ng; omega)
      have q := j.trans ha
      rw [← Int.natCast_natAbs] at q
      exact_mod_cast q
    exact max_le (k _ _ hu x) (max_le (k _ _ hv y) (k _ _ hr w))
  · unfold touches
    apply mul_left_cancel₀ ng
    rw [hu,hv,hr] at l
    linear_combination l
#print axioms primitiveHit
end
end TraceSeven.Lattice
