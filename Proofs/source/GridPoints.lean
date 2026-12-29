import GridGrowth
import SurfaceBound
open HeightDet Finset Polynomial HeightCount
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {k H d a b n : ℕ} {g : Grid[X]}

def pairsAt (k d a b n : ℕ) := (box d ×ˢ box d).filter fun p =>
  simpleAt k (tuple d a b n p.1 p.2)

theorem smallPair (hd : d ≤ H) (ha : a ≤ H) (hb : b ≤ H) (hn : n ≤ H)
    {x y : ℤ} (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) :
    Small H ((atPair x y).comp (plane d a b n)) := by
  intro i
  cases i with
  | none => simp [plane,hd]
  | some i => fin_cases i <;> simp [plane,atPair,ha,hb,hn,hx,hy]

def Ready (P : Bi[X]) (H E A : ℕ) (S : Finset Triple) :=
  gridOK S H ∧ Set.InjOn Prod.fst (↑S : Set Triple) ∧
  (∀ u ∈ S, eligible P H E u) ∧
  (∀ u ∈ S, slope P u ≠ 0 ∧ (slope P u).natAbs ≤ H^A)

theorem prepare (h : GridModel (family k) g) :
    ∃ E A : ℕ, ∀ H : ℕ, 2 ≤ H → ∀ d a b n : ℕ, d ≠ 0 → d ≤ H → a ≤ H → b ≤ H →
      n ≤ H → ∃ S : Finset Triple, S.card = (pairsAt k d a b n).card ∧
        Ready (g.map (plane d a b n)) H E A S := by
  obtain ⟨E,A,w⟩ := heights h.1
  refine ⟨E,A,fun H large d a b n hd le ha hb hn => ?_⟩
  let T := pairsAt k d a b n
  let P := g.map (plane d a b n)
  have roots : ∀ i ∈ T, ∃ z : ℤ, (fiber P i.1 i.2).eval z = 0 ∧
      (fiber P i.1 i.2).derivative.eval z ≠ 0 := fun _ hi => gridRoot h hd (mem_filter.mp hi).2
  choose! z hz using roots
  let v : ℕ × ℕ → Triple := fun i => ((i.1,i.2),z i)
  have inj : Function.Injective (fun i => (v i).1) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    simpa [v] using e
  have bound (i) (hi : i ∈ T) : i.1 ≤ H ∧ i.2 ≤ H := by
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hi).1
    exact ⟨(mem_Icc.mp x).2.trans le,(mem_Icc.mp y).2.trans le⟩
  have size (i) (hi : i ∈ T) : (z i).natAbs ≤ H^E ∧ (slope P (v i)).natAbs ≤ H^A := by
    obtain ⟨x,y⟩ := bound i hi
    have r := (hz i hi).1
    unfold fiber P at r
    rw [Polynomial.map_map] at r
    have t := w H large _ (smallPair le ha hb hn (by simpa using x : (i.1:ℤ).natAbs ≤ H)
      (by simpa using y : (i.2:ℤ).natAbs ≤ H)) _ r
    rw [← Polynomial.map_map] at t
    exact t
  refine ⟨T.image v,card_image_of_injective _ (fun _ _ e => inj (congrArg Prod.fst e)),?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨x,y⟩ := bound i hi
    simp [v,x,y]
  · intro u hu t ht e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact congrArg v (inj e)
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨x,y⟩ := bound i hi
    refine ⟨(hz i hi).1,by simp [v,x],by simp [v,y],?_⟩
    have t := (size i hi).1
    have l : |z i| ≤ ((H^E : ℕ) : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast t
    simpa only [Nat.cast_pow] using l
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact ⟨(hz i hi).2,(size i hi).2⟩
#print axioms prepare
end
end TraceSeven
