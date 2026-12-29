import GridBad
import GridPoints
open HeightCount Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

abbrev Idx := ℕ × ℕ × ℕ × ℕ
def valid (i : Idx) := ordinary (i.2.1/(i.1:ℚ)) (i.2.2.1/(i.1:ℚ)) (i.2.2.2/(i.1:ℚ))
def slices (H : ℕ) := (box H ×ˢ box H ×ˢ box H ×ˢ box H).filter valid
def dots (k : ℕ) (i : Idx) := pairsAt k i.1 i.2.1 i.2.2.1 i.2.2.2
def embed (i : Idx) (p : ℕ × ℕ) := tuple i.1 i.2.1 i.2.2.1 i.2.2.2 p.1 p.2

theorem slicesSize (H : ℕ) : (slices H).card ≤ H^4 := by
  apply (card_filter_le _ _).trans
  simp only [card_product,box_card]
  exact le_of_eq (by ring)

theorem sumGrid (k H : ℕ) : (regularSet k H).card ≤ ∑ i ∈ slices H, (dots k i).card := by
  let T := fun i => (dots k i).image (embed i)
  refine le_trans (card_le_card (t := (slices H).biUnion T) ?_)
    (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le))
  intro u hu
  obtain ⟨m,reg⟩ := mem_filter.mp hu
  obtain ⟨p,r⟩ := mem_filter.mp m
  obtain ⟨d,hd,f⟩ := mem_points.mp p
  obtain ⟨a,ha,ea⟩ := f 0
  obtain ⟨b,hb,eb⟩ := f 1
  obtain ⟨x,hx,ex⟩ := f 2
  obtain ⟨y,hy,ey⟩ := f 3
  obtain ⟨n,hn,en⟩ := f 4
  have sub : box d ⊆ box H := Icc_subset_Icc le_rfl (mem_Icc.mp hd).2
  have e : tuple d a b n x y = u := by
    funext j
    fin_cases j <;> simp [tuple,ea,eb,ex,ey,en]
  refine mem_biUnion.mpr ⟨(d,a,b,n),mem_filter.mpr ⟨mem_product.mpr ⟨hd,
    mem_product.mpr ⟨sub ha,mem_product.mpr ⟨sub hb,sub hn⟩⟩⟩,?_⟩,?_⟩
  · change ordinary (a/(d:ℚ)) (b/(d:ℚ)) (n/(d:ℚ))
    rw [ea,eb,en]
    exact reg
  refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩,e⟩
  exact e.symm ▸ r

def total (k H : ℕ) := ∑ i ∈ slices H, (dots k i).card
theorem totalBound (H : ℕ) :
    (HalfMass.exceptions 7 H).card ≤ total 1 H + total 2 H + total 3 H +
      (cost + 3*excluded.totalDegree)*H^5 := by
  have h := traceBound H
  have a (k) : (simpleSet k H).card ≤ total k H + excluded.totalDegree*H^5 :=
    (badCount k H).trans (Nat.add_le_add_right (sumGrid k H) _)
  have x := a 1
  have y := a 2
  have z := a 3
  rw [add_mul,mul_assoc]
  omega
#print axioms totalBound
end
end TraceSeven
