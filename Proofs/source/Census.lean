import Packing
import RationalDensity
open Finset Polynomial HilbertLocal PositiveRegion GenericSeven
namespace HeightCount
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def Wins (u : Point) : Prop := ∃ h : realPoint u ∈ region, success (realize (realPoint u) h)
def census (W : Set U) (H : ℕ) := (points H).filter fun u => realPoint u ∈ W ∩ region
def good (W : Set U) (H : ℕ) := (census W H).filter Wins
def bad (W : Set U) (H : ℕ) := (census W H).filter fun u => ¬ Wins u

theorem split (W : Set U) (H : ℕ) :
    (good W H).card + (bad W H).card = (census W H).card :=
  card_filter_add_card_filter_not _

theorem cube {u : Point} (h : realPoint u ∈ region) (i : Fin 5) : 0 < u i ∧ u i ≤ 1 := by
  let w := realPoint u
  have a : 0 < w 0 := h.1 0
  have b : 0 < w 1 := h.1 1
  have c : 0 < 1-w 0-w 1 := h.1 2
  have l : 0 < w 2 := h.2.1 0 1
  have m : 0 < w 3 := h.2.1 0 2
  have f : 0 < w 4 := h.2.1 1 2
  have p : 0 < w 0-w 2-w 3 := h.2.1 0 0
  have q : 0 < w 1-w 2-w 4 := h.2.1 1 1
  suffices 0 < w i ∧ w i ≤ 1 by
    change 0 < (u i : ℝ) ∧ (u i : ℝ) ≤ 1 at this
    exact_mod_cast this
  fin_cases i
  · exact ⟨a,show w 0 ≤ 1 by linarith⟩
  · exact ⟨b,show w 1 ≤ 1 by linarith⟩
  · exact ⟨l,le_trans (show w 2 ≤ w 0 by linarith) (by linarith)⟩
  · exact ⟨m,le_trans (show w 3 ≤ w 0 by linarith) (by linarith)⟩
  · exact ⟨f,le_trans (show w 4 ≤ w 1 by linarith) (by linarith)⟩

theorem packWins (m : ℕ) (k : Fin 5 → ℤ) {n : ℕ} {x : Raw}
    (hx : x ∈ samples n) (h : realPoint (pack m k x) ∈ region) : Wins (pack m k x) := by
  let F := realize (realPoint (pack m k x)) h
  have r := ratLaw _ h
  obtain ⟨_,ind,low,avoid,crit⟩ := PositiveRegion.interior _ h
  refine ⟨h,r,F.rat_mass r,fun i j => ⟨F.rat_transition r i j,?_⟩,low,avoid,crit,
    selected F (packSat m k hx) (coords _ h).symm ind low⟩
  exact div_pos (h.2.1 i j) (h.1 i)

theorem scaled {W : Set U} (hw : IsOpen W) (hn : (W ∩ region).Nonempty) :
    ∃ A : ℕ, 0 < A ∧ ∀ n H : ℕ, A*n ≤ H → n^6 ≤ 13*(good W H).card := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hw.inter isOpen_region) x hx
  obtain ⟨m,hm⟩ := exists_nat_gt (286/ε)
  have hd : (0:ℝ) < D m := by exact_mod_cast posD m
  have t : 286/(D m : ℝ) < ε := by
    rw [div_lt_iff₀ hd,mul_comm,← div_lt_iff₀ hε]
    apply hm.trans_le
    unfold D
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let k := roundDown x m
  have pd := posD m
  refine ⟨(D m).toNat*716,by omega,fun n H le => (card_samples n).trans
    (Nat.mul_le_mul_left _ (card_le_card_of_injOn (pack m k) ?_ (packInj m k)))⟩
  intro y hy
  have ok : realPoint (pack m k y) ∈ W ∩ region := by
    apply hball
    rw [Metric.mem_ball]
    refine (dist_triangle _ (realPoint (grid m k)) _).trans_lt ?_
    apply (add_lt_add (close m k hy) (approximate x m)).trans_le
    rw [← add_div,show (143:ℝ)+143=286 by norm_num]
    exact t.le
  have e := packHeight m k hy (cube ok.2)
  obtain ⟨d,hd',r⟩ := mem_points.mp e
  have u := mem_Icc.mp hd'
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_points.mpr ⟨d,mem_Icc.mpr ⟨u.1,u.2.trans le⟩,r⟩,ok⟩,
    packWins m k hy ok.2⟩

theorem positiveShare {W : Set U} (hw : IsOpen W) (hn : (W ∩ region).Nonempty) :
    ∃ C : ℕ, 0 < C ∧ ∀ H ≥ C, H^6 ≤ C * (good W H).card := by
  obtain ⟨A,hA,e⟩ := scaled hw hn
  have a : A ≤ (2*A)^6 * 13 := by
    have b := Nat.le_self_pow (by decide : 6 ≠ 0) (2*A)
    omega
  refine ⟨(2*A)^6*13,hA.trans_le a,fun H h => ?_⟩
  have hh : H ≤ 2*A*(H/A) := by
    have z := Nat.div_add_mod H A
    have l := Nat.mod_lt H hA
    have l₂ := Nat.mul_le_mul_left A ((Nat.le_div_iff_mul_le hA).mpr (by simpa using a.trans h : 1*A ≤ H))
    rw [mul_assoc]
    omega
  calc
    H^6 ≤ (2*A*(H/A))^6 := Nat.pow_le_pow_left hh _
    _ ≤ _ := by rw [mul_pow,mul_assoc]; exact Nat.mul_le_mul_left _ (e _ H (Nat.mul_div_le _ _))
#print axioms positiveShare
end
end HeightCount
