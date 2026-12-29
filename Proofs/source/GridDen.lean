import TraceSlice
open Polynomial HeightDet GenericSeven
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 1600000
abbrev Grid := MvPolynomial (Option (Fin 5)) ℤ
def subGrid (d : ℕ) (y : Fin 5 → Q2) : Grid →+* Q2 :=
  MvPolynomial.eval₂Hom (Int.castRingHom Q2) (fun i => Option.elim i (d:Q2) y)
def param (d : ℕ) (y : Fin 5 → Q2) : A →+* Q2 :=
  MvPolynomial.eval₂Hom q (fun i => y i * q (d:ℚ)⁻¹)

def Scalar (m : Grid) := ∀ d : ℕ, d ≠ 0 →
  ∃ t : ℚ, t ≠ 0 ∧ ∀ y, subGrid d y m = q t

theorem Scalar.mul {m n : Grid} (h : Scalar m) (g : Scalar n) : Scalar (m*n) := by
  intro d hd
  obtain ⟨a,ha,e⟩ := h d hd
  obtain ⟨b,hb,f⟩ := g d hd
  exact ⟨a*b,mul_ne_zero ha hb,fun y => by rw [map_mul,e,f,map_mul]⟩

def Lifts (m : Grid) (p : A) :=
  ∃ g : Grid, ∀ d : ℕ, d ≠ 0 → ∀ y, subGrid d y g = subGrid d y m * param d y p

theorem clearOne (p : A) : ∃ m, Scalar m ∧ Lifts m p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨(a.den : Grid),?_,(a.num : Grid),?_⟩
    · intro d _
      exact ⟨a.den,by exact_mod_cast a.den_ne_zero,fun y => by rw [map_natCast,map_natCast]⟩
    intro d _ y
    rw [map_intCast,map_natCast,param,MvPolynomial.eval₂Hom_C,
      ← map_natCast q,← map_mul,← map_intCast q]
    congr 1
    rw [mul_comm]
    exact (div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp a.num_div_den
  | add p r hp hr =>
    obtain ⟨m,hm,f,hf⟩ := hp
    obtain ⟨n,hn,g,hg⟩ := hr
    refine ⟨m*n,hm.mul hn,f*n+g*m,fun d hd y => ?_⟩
    rw [map_add,map_mul,map_mul,hf d hd,hg d hd,map_mul,map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,hm,f,hf⟩ := hp
    have ht : Scalar (MvPolynomial.X none) := by
      intro d hd
      exact ⟨d,by exact_mod_cast hd,fun y => by simp [subGrid]⟩
    refine ⟨m*MvPolynomial.X none,hm.mul ht,f*MvPolynomial.X (some i),fun d hd y => ?_⟩
    rw [map_mul,hf d hd,map_mul,map_mul]
    have z : (d:Q2)*q (d:ℚ)⁻¹ = 1 := by
      rw [← map_natCast q,← map_mul,mul_inv_cancel₀ (by exact_mod_cast hd : (d:ℚ) ≠ 0),map_one]
    rw [show subGrid d y (MvPolynomial.X (some i)) = y i by simp [subGrid],
      show subGrid d y (MvPolynomial.X none) = d by simp [subGrid],
      show param d y (MvPolynomial.X i) = y i * q (d:ℚ)⁻¹ by simp [param]]
    linear_combination -(subGrid d y m * param d y p * y i) * z
end
end TraceSeven
