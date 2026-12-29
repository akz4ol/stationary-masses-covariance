import GridDen
import TraceScale
open Polynomial HeightDet GenericSeven Finset
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2000000

theorem clearAll (p : A[X]) (n : ℕ) :
    ∃ m, Scalar m ∧ ∀ i < n, Lifts m (p.coeff i) := by
  induction n with
  | zero => exact ⟨1,fun _ _ => ⟨1,one_ne_zero,fun _ => by simp⟩,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨m,hm,h⟩ := ih
    obtain ⟨t,ht,f,hf⟩ := clearOne (p.coeff n)
    refine ⟨m*t,hm.mul ht,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact ⟨m*f,fun d hd y => by rw [map_mul,hf d hd,map_mul,mul_assoc]⟩
    obtain ⟨g,hg⟩ := h i lt
    exact ⟨g*t,fun d hd y => by rw [map_mul,hg d hd,map_mul]; ring⟩

def GridModel (p : A[X]) (g : Grid[X]) :=
  g.Monic ∧ ∀ d : ℕ, d ≠ 0 → ∃ t : ℚ, t ≠ 0 ∧ ∀ y,
    g.map (subGrid d y) = (p.map (param d y)).scaleRoots (q t)

theorem gridModel {p : A[X]} (hp : p.Monic) : ∃ g, GridModel p g := by
  obtain ⟨m,hm,h⟩ := clearAll p p.natDegree
  unfold Lifts at h
  choose! f hf using h
  let b (i : ℕ) := f i * m^(p.natDegree-i-1)
  let g : Grid[X] := X^p.natDegree + ∑ i ∈ range p.natDegree, C (b i) * X^i
  have mg : g.Monic := monic_X_pow_add (by simp_rw [← Fin.sum_univ_eq_sum_range,degree_sum_fin_lt])
  refine ⟨g,mg,fun d hd => ?_⟩
  obtain ⟨t,ht,w⟩ := hm d hd
  refine ⟨t,ht,fun y => ?_⟩
  let r := (p.map (param d y)).scaleRoots (q t)
  have mr : r.Monic := (monic_scaleRoots_iff _).mpr (hp.map _)
  have dr : r.natDegree = p.natDegree := by unfold r; rw [natDegree_scaleRoots,hp.natDegree_map]
  change g.map (subGrid d y) = r
  unfold g
  rw [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_pow,Polynomial.map_X]
  conv_rhs => rw [mr.as_sum,dr]
  congr 1
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
  have e : r.coeff i = param d y (p.coeff i) * q t ^ (p.natDegree-i) := by
    unfold r
    rw [coeff_scaleRoots,coeff_map,hp.natDegree_map]
  unfold b
  rw [e,map_mul,hf i lt d hd,map_pow,w]
  congr 2
  rw [show p.natDegree-i = (p.natDegree-i-1)+1 by omega,pow_succ]
  simp only [Nat.add_sub_cancel]
  ring
#print axioms gridModel
end
end TraceSeven
