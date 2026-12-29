import LineOffsets
open HeightDet NormCount Finset
namespace TraceSeven
open scoped Classical
set_option maxHeartbeats 1600000
theorem nSmall {H n : ℕ} (h : 2^18 ≤ H) (s : n^18 ≤ 2^18*H) : n^7 ≤ H := by
  by_cases t : n ≤ 3
  · exact (Nat.pow_le_pow_left t 7).trans ((by decide : 3^7 ≤ 2^18).trans h)
  have a : 2^18 ≤ n^11 := (by decide : 2^18 ≤ 4^11).trans
    (Nat.pow_le_pow_left (by omega) _)
  apply le_of_mul_le_mul_left _ (by decide : 0 < 2^18)
  exact (Nat.mul_le_mul_right _ a).trans (by rw [← pow_add]; exact s)

theorem offsetSizes {H : ℕ} {i : Idx} {v : Pair} (hi : i ∈ slices H)
    (x : |v.1| ≤ H) (y : |v.2| ≤ H) :
    |first i v| ≤ 4*(H:ℤ)^2 ∧ |second i v| ≤ 4*(H:ℤ)^2 ∧ |third i| ≤ 4*(H:ℤ)^2 := by
  obtain ⟨d,q⟩ := mem_product.mp (mem_filter.mp hi).1
  obtain ⟨a,q⟩ := mem_product.mp q
  obtain ⟨b,t⟩ := mem_product.mp q
  have u : (i.1:ℤ) ≤ H := by exact_mod_cast (mem_Icc.mp d).2
  have l : (i.2.1:ℤ) ≤ H := by exact_mod_cast (mem_Icc.mp a).2
  have r : (i.2.2.1:ℤ) ≤ H := by exact_mod_cast (mem_Icc.mp b).2
  have j : (i.2.2.2:ℤ) ≤ H := by exact_mod_cast (mem_Icc.mp t).2
  have m : |restMass i| ≤ 3*(H:ℤ) := by unfold restMass; rw [abs_le]; omega
  have cut {a b c e : ℤ} (w : |a| ≤ H) (s : |b| ≤ H) (k : |c| ≤ H)
      (z : |e| ≤ 3*(H:ℤ)) : |a*b-c*e| ≤ 4*(H:ℤ)^2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul w s (abs_nonneg _) (by positivity))
      (mul_le_mul k z (abs_nonneg _) (by positivity))).trans (by nlinarith)
  exact ⟨cut (by rw [abs_le]; omega) x (by rw [abs_le]; omega) (by rw [abs_le]; omega),cut (by rw [abs_le]; omega) y (by rw [abs_le]; omega) m,
    cut (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega) m⟩
#print axioms offsetSizes
end TraceSeven
