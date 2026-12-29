import DropCount
open Finset
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000
def planeTotal (H : ℕ) := ∑ i ∈ slices H, (planes H i).card
def parabolaTotal (H : ℕ) := ∑ i ∈ slices H, (parabolas H i).card
theorem DenseCensus.casesBound {k H R : ℕ} {m : Model k} (w : DenseCensus m H R)
    (large : 2^18 ≤ H) (pos : 0 < k) (ks : k ≤ 3) :
    R ≤ planeTotal H + parabolaTotal H + 2*H^5 := by
  obtain ⟨t,rfl,f⟩ := w
  apply (sum_le_sum (fun i h => (f i h).casesBound h large pos ks)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul]
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_right _ (slicesSize H)).trans
  exact le_of_eq (by ring)

theorem curveReduction :
    ∃ B H₀ : ℕ, ∀ H ≥ H₀,
      (HalfMass.exceptions 7 H).card ≤ 3*(planeTotal H + parabolaTotal H) + B*H^5 := by
  obtain ⟨a,b,c,d,e,f⟩ := denseReduction
  refine ⟨d+6,max e (2^18),fun H h => ?_⟩
  obtain ⟨r,l⟩ := max_le_iff.mp h
  obtain ⟨x,y,z,p,q,t,u⟩ := f H r
  have i := p.casesBound l (by decide) (by decide)
  have j := q.casesBound l (by decide) (by decide)
  have k := t.casesBound l (by decide) (by decide)
  rw [add_mul]
  omega
#print axioms curveReduction
end
end TraceSeven
