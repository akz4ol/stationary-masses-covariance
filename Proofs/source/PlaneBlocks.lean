import PlaneSteps
open Finset
namespace TraceSeven.Lattice
set_option maxHeartbeats 1800000
theorem sameBlock {x y : ℤ} {k : ℕ} (h : (k:ℤ) ∣ x-y)
    (e : x/k = y/k) : x = y := by
  have m : y % (k:ℤ) = x % (k:ℤ) := Int.modEq_iff_dvd.mpr h
  have t := Int.emod_add_mul_ediv x (k:ℤ)
  rw [← m,e,Int.emod_add_mul_ediv] at t
  exact t.symm

theorem blockMem {x : ℤ} {k H : ℕ} (n : k ≠ 0) (h : x ∈ interval H) :
    x/(k:ℤ) ∈ interval (H/k) := by
  obtain ⟨l,r⟩ := mem_Icc.mp h
  apply mem_Icc.mpr
  rw [Int.natCast_ediv]
  exact ⟨Int.ediv_nonneg l (by omega),Int.ediv_le_ediv (by omega) r⟩

theorem blockSize {g k H : ℕ} (hg : g ≠ 0) (hk : k ≠ 0) (p : 1 ≤ H) :
    (H/k+1)*(H/g+1)*(g*k) ≤ H^2+3*H*(g*k) := by
  have a : (H/k+1)*k ≤ H+k := by rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have b : (H/g+1)*g ≤ H+g := by rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have x : k ≤ g*k := Nat.le_mul_of_pos_left _ (by omega)
  have y : g ≤ g*k := Nat.le_mul_of_pos_right _ (by omega)
  calc
    _ = (H/k+1)*k*((H/g+1)*g) := by ring
    _ ≤ (H+k)*(H+g) := Nat.mul_le_mul a b
    _ = H^2+H*k+H*g+g*k := by ring
    _ ≤ H^2+H*(g*k)+H*(g*k)+H*(g*k) := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left H x) _)
        (Nat.mul_le_mul_left H y)) (Nat.le_mul_of_pos_left _ p)
    _ = _ := by ring
#print axioms blockSize
end TraceSeven.Lattice
