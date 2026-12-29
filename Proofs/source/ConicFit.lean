import GramPlane
import SmallKernel
import Diagonal
import Mathlib.Tactic.FinCases
open Polynomial Finset HeightDet
namespace NormCount
noncomputable section
set_option maxHeartbeats 2200000
abbrev Co := Fin 6 → ℤ
def eqn (q : Co) (x y : ℤ) :=
  q 0*x^2 + q 1*x*y + q 2*y^2 + q 3*x + q 4*y + q 5
def six (x y : ℤ) : Co := ![x^2,x*y,y^2,x,y,1]
def readSix (F : Q2) : Fin 6 → ℚ :=
  ![(F.coeff 0).coeff 2,(F.coeff 1).coeff 1,(F.coeff 2).coeff 0,
    (F.coeff 0).coeff 1,(F.coeff 1).coeff 0,(F.coeff 0).coeff 0]

theorem evaluate (F : Q2) (h : quad F) (x y : ℤ) :
    (∑ i : Fin 6, (six x y i : ℚ)*readSix F i) = ratPair x y F := by
  obtain ⟨a,b,c,d⟩ := h
  conv_rhs => rw [expandTwo F a.snd,expandTwo (F.coeff 0) (a.size 0),
    expandTwo (F.coeff 1) (a.size 1),expandTwo (F.coeff 2) (a.size 2)]
  simp [Fin.sum_univ_succ,six,readSix,b,c,d,ratPair,eval₂_mul,eval₂_add,eval₂_pow]
  ring

theorem readSixNe {F : Q2} (h : quad F) (nz : F ≠ 0) : readSix F ≠ 0 := by
  intro e
  apply nz
  have v : ∀ i, readSix F i = 0 := fun i => congrFun e i
  have s := v 0
  have t := v 1
  have w := v 2
  have l := v 3
  have m := v 4
  have j := v 5
  simp [readSix] at s t w l m j
  obtain ⟨a,b,c,d⟩ := h
  rw [expandTwo F a.snd,expandTwo (F.coeff 0) (a.size 0),
    expandTwo (F.coeff 1) (a.size 1),expandTwo (F.coeff 2) (a.size 2)]
  simp [s,t,w,l,m,j,b,c,d]

theorem sixBound {n : ℕ} (hn : 1 ≤ n) {x y : ℤ}
    (hx : |x| ≤ (n:ℤ)^11) (hy : |y| ≤ (n:ℤ)^11) (i : Fin 6) :
    |six x y i| ≤ (n:ℤ)^22 := by
  have p : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  have l : (n:ℤ)^11 ≤ (n:ℤ)^22 := pow_le_pow_right₀ p (by decide)
  have g : (n:ℤ)^22 = (n:ℤ)^11 * (n:ℤ)^11 := by ring
  fin_cases i
  · change |x^2| ≤ _
    rw [sq,abs_mul,g]; exact mul_le_mul hx hx (abs_nonneg _) (by positivity)
  · change |x*y| ≤ _
    rw [abs_mul,g]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  · change |y^2| ≤ _
    rw [sq,abs_mul,g]; exact mul_le_mul hy hy (abs_nonneg _) (by positivity)
  · exact hx.trans l
  · exact hy.trans l
  · change |(1:ℤ)| ≤ _
    rw [abs_one]; exact one_le_pow₀ p

theorem fitSix {n : ℕ} (hn : 720 ≤ n) {F : Q2} (h : quad F) (nz : F ≠ 0)
    (S : Finset (ℤ × ℤ)) (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11 ∧
      ratPair u.1 u.2 F = 0) :
    ∃ q : Co, q ≠ 0 ∧ (∀ i, |q i| ≤ (n:ℤ)^133) ∧ ∀ u ∈ S, eqn q u.1 u.2 = 0 := by
  have p : 1 ≤ (n:ℤ) := by omega
  obtain ⟨q,t,b,w⟩ := smallKernel (fun u : ↥S => six u.val.1 u.val.2)
    (one_le_pow₀ p (n := 22))
    (fun u => sixBound (by omega) (pts _ u.property).1 (pts _ u.property).2.1)
    _ (readSixNe h nz) (fun u => (evaluate F h _ _).trans (pts _ u.property).2.2)
  refine ⟨q,t,fun i => (b i).trans ?_,fun u hu => ?_⟩
  · rw [Fintype.card_fin,← pow_mul]
    conv_rhs => rw [show 133 = 22*6+1 by decide,pow_succ']
    exact mul_le_mul_of_nonneg_right (by norm_num [Nat.factorial]; omega) (by positivity)
  have z := w ⟨u,hu⟩
  simp [Fin.sum_univ_succ,six] at z
  unfold eqn
  linear_combination z
end
end NormCount
