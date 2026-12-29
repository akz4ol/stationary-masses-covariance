import QuadPatch
import Mathlib.Data.Int.Interval
open Finset
namespace HeightDet
set_option maxHeartbeats 1200000
variable {n : ℕ}
theorem shortDiff {I : Type} (S : Finset I) (x : I → ℤ)
    (hn : 1 ≤ n) (bd : ∀ u ∈ S, |x u| ≤ (n:ℤ)^11) (many : 3*n^4 < S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ |x u - x v| < (n:ℤ)^7 := by
  let B := (n:ℤ)^7
  let R := (n:ℤ)^11
  let L := 2*(n:ℤ)^4
  let f (u : I) := (x u + R) / B
  have p : 0 < B := by unfold B; positivity
  have l : 0 ≤ L := by unfold L; positivity
  have e : L*B = 2*R := by unfold B L R; ring
  have maps : Set.MapsTo f S (Icc 0 L : Finset ℤ) := by
    intro u hu
    obtain ⟨a,b⟩ := abs_le.mp (bd u hu)
    change -R ≤ x u at a
    change x u ≤ R at b
    apply mem_Icc.mpr
    refine ⟨Int.ediv_nonneg (by omega) p.le,?_⟩
    have w : f u < L+1 := by
      apply (Int.ediv_lt_iff_lt_mul p).mpr
      rw [add_mul,e,one_mul]
      omega
    omega
  have few : (Icc 0 L : Finset ℤ).card < S.card := by
    rw [Int.card_Icc]
    have a : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
    have z : L = ((2*n^4 : ℕ) : ℤ) := by simp [L]
    omega
  obtain ⟨u,hu,v,hv,ne,w⟩ := exists_ne_map_eq_of_card_lt_of_maps_to few maps
  refine ⟨u,hu,v,hv,ne,?_⟩
  have z (i : I) : 0 ≤ (x i+R) % B ∧ (x i+R) % B < B :=
    ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩
  have d : x u - x v = (x u+R)%B - (x v+R)%B := by
    have t := congrArg (fun i => B*i) w
    unfold f at t
    have h := Int.emod_add_mul_ediv (x u+R) B
    have g := Int.emod_add_mul_ediv (x v+R) B
    omega
  change _ < B
  rw [d,abs_lt]
  have := z u
  have := z v
  omega
end HeightDet
