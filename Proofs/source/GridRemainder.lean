import GridSurface
open HeightDet Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def options (k H A B L M : ℕ) (i : Idx) : Set ℕ :=
  insert (dots k i).card {r | ∃ (g : Polynomial Grid) (E D : ℕ) (S : Finset Triple) (n : ℕ) (C : Finset Patch) (fs : Patch → Finset Bi),
    GridModel (family k) g ∧ SurfaceData k H E A D g i S n C ∧
    (∀ p ∈ C, (fs p).card ≤ B ∧ ∀ F ∈ fs p, LargeCurve F L ∧ F.natDegree ≤ L) ∧
    r = (S \ collected S C fs n M).card}

def leftOver (k H A B L M : ℕ) := ∑ i ∈ slices H, sInf (options k H A B L M i)
def rate (k A B L M : ℕ) := overhead A * Nat.choose 7 k * B * Kcurve L M * 2^18

theorem sumBound (k H A B L M : ℕ) :
    total k H ≤ leftOver k H A B L M + rate k A B L M * H^5 := by
  have step (i : Idx) :
      (dots k i).card ≤ sInf (options k H A B L M i) + rate k A B L M * H := by
    have w : (options k H A B L M i).Nonempty := ⟨_,Set.mem_insert _ _⟩
    unfold options
    rcases (Set.mem_insert_iff.mp (Nat.sInf_mem w)) with e|e
    · rw [e]; exact Nat.le_add_right _ _
    obtain ⟨g,E,D,S,n,C,fs,_,h,u,v⟩ := e
    rw [v,← h.count]
    exact h.bound B L M fs u
  unfold total leftOver
  apply (sum_le_sum (s := slices H) (fun i _ => step i)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_right _ (slicesSize H)).trans
  exact le_of_eq (by ring)

theorem allBound (H A₁ A₂ A₃ B L M : ℕ) :
    (HalfMass.exceptions 7 H).card ≤
      leftOver 1 H A₁ B L M + leftOver 2 H A₂ B L M + leftOver 3 H A₃ B L M +
      (cost + 3*excluded.totalDegree + rate 1 A₁ B L M + rate 2 A₂ B L M +
        rate 3 A₃ B L M) * H^5 := by
  have x := sumBound 1 H A₁ B L M
  have y := sumBound 2 H A₂ B L M
  have z := sumBound 3 H A₃ B L M
  have h := totalBound H
  simp only [add_mul] at h ⊢
  omega
#print axioms allBound
end
end TraceSeven
