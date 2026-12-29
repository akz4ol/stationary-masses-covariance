import DropAffine
import PathCases
open NormCount Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {i : Idx} {H : ℕ}
def interval (H : ℕ) := Icc (0:ℤ) (H:ℤ)
def square (H : ℕ) := interval H ×ˢ interval H
theorem intervalSize (H : ℕ) : (interval H).card = H+1 := by
  simp [interval,Int.card_Icc]

theorem dropCount (hi : i ∈ slices H) :
    ((square H).filter fun v => (original i v).coeff 7 = 0).card ≤ H+1 := by
  obtain ⟨a,b,c,n,e⟩ := dropConstraint hi
  let T := (square H).filter fun v => (original i v).coeff 7 = 0
  have f {v} (hv : v ∈ T) : a*v.1+b*v.2+c = 0 := (e v).symm.trans (mem_filter.mp hv).2
  have g {v} (hv : v ∈ T) := mem_product.mp (mem_filter.mp hv).1
  change T.card ≤ _
  rw [← intervalSize H]
  by_cases x : a = 0
  · by_cases y : b = 0
    · have z : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        have l := f hv
        rw [x,y,zero_mul,zero_mul,zero_add,zero_add] at l
        exact n.elim (· x) (fun t => t.elim (· y) (· l))
      rw [z,card_empty]; exact Nat.zero_le _
    apply card_le_card_of_injOn Prod.fst (fun _ h => (g h).1)
    intro u hu v hv r
    have s := (f hu).trans (f hv).symm
    rw [x,zero_mul,zero_mul,zero_add,zero_add] at s
    exact Prod.ext r (Int.cast_injective (α := ℚ) (mul_left_cancel₀ y (add_right_cancel s)))
  apply card_le_card_of_injOn Prod.snd (fun _ h => (g h).2)
  intro u hu v hv r
  have s := (f hu).trans (f hv).symm
  rw [r] at s
  exact Prod.ext (Int.cast_injective (α := ℚ) (mul_left_cancel₀ x
    (add_right_cancel (add_right_cancel s)))) r

def planes (H : ℕ) (i : Idx) := (square H).filter fun v => planeHit i v H
def parabolas (H : ℕ) (i : Idx) := (square H).filter (paraHit i)

theorem DenseSlice.casesBound {k x : ℕ} {m : Model k} (s : DenseSlice m H i x)
    (hi : i ∈ slices H) (large : 2^18 ≤ H) (pos : 0 < k) (ks : k ≤ 3) :
    x ≤ (planes H i).card + (parabolas H i).card + 2*H := by
  obtain ⟨V,rfl,h⟩ := s.projected hi large pos ks
  let T := (square H).filter fun v => (original i v).coeff 7 = 0
  have sub : V ⊆ (planes H i ∪ parabolas H i) ∪ T := by
    intro v hv
    obtain ⟨⟨a,b,c,d⟩,g⟩ := h v hv
    have u : v ∈ square H := mem_product.mpr ⟨mem_Icc.mpr ⟨a,b⟩,mem_Icc.mpr ⟨c,d⟩⟩
    rcases g with g|g|g
    · exact mem_union_right _ (mem_filter.mpr ⟨u,g⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨u,g⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨u,g⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_union_le _ _) ((dropCount hi).trans (by omega))))
#print axioms DenseSlice.casesBound
end
end TraceSeven
