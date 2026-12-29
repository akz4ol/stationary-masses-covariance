import ShortDiff
open Finset
namespace HeightDet
variable {n : ℕ}
def shortVec (n : ℕ) (a b : ℚ) := ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧
  |x| < (n:ℤ)^7 ∧ |y| < (n:ℤ)^7 ∧ a*x + b*y = 0

theorem minorStep {a b : ℚ} (h : |a| ≤ |b|) (nz : b ≠ 0)
    {x y : ℤ} (w : a*x+b*y = 0) : |y| ≤ |x| := by
  have e : b*y = -(a*x) := by linarith
  have t : |(y:ℚ)| ≤ |(x:ℚ)| := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr nz)
    rw [← abs_mul,e,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  exact_mod_cast t

theorem richLine {a b c : ℚ} (nz : a ≠ 0 ∨ b ≠ 0) (hn : 1 ≤ n)
    (S : Finset (ℤ × ℤ)) (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧
      |u.2| ≤ (n:ℤ)^11 ∧ a*u.1 + b*u.2 = c) (many : 3*n^4 < S.card) :
    shortVec n a b := by
  have diff (u) (hu : u ∈ S) (v) (hv : v ∈ S) :
      a*((u.1-v.1:ℤ):ℚ)+b*((u.2-v.2:ℤ):ℚ) = 0 := by
    push_cast
    linear_combination (pts u hu).2.2 - (pts v hv).2.2
  have sep (u v : ℤ × ℤ) (e : u ≠ v) : u.1-v.1 ≠ 0 ∨ u.2-v.2 ≠ 0 := by
    by_contra! h
    exact e (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  rcases le_total |a| |b| with h|h
  · have nb : b ≠ 0 := by
      intro e
      simp [e] at h
      exact (nz.resolve_right (not_not.mpr e)) h
    obtain ⟨u,hu,v,hv,e,g⟩ := shortDiff S Prod.fst hn (fun t ht => (pts t ht).1) many
    have w := diff u hu v hv
    exact ⟨_,_,sep u v e,g,(minorStep h nb w).trans_lt g,w⟩
  have na : a ≠ 0 := by
    intro e
    simp [e] at h
    exact (nz.resolve_left (not_not.mpr e)) h
  obtain ⟨u,hu,v,hv,e,g⟩ := shortDiff S Prod.snd hn (fun t ht => (pts t ht).2.1) many
  have w := diff u hu v hv
  exact ⟨_,_,sep u v e,(minorStep h na ((add_comm _ _).trans w)).trans_lt g,g,w⟩
#print axioms richLine
end HeightDet
