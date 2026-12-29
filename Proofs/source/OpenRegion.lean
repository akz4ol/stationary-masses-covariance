import Optimum
open Matrix PhyLean PhyLean.Reversible PhyLean.Reversible.InteriorExample GenericSeven
namespace PositiveRegion
noncomputable section
set_option maxHeartbeats 3000000

abbrev U := Fin 5 → ℝ
def mass (u : U) : Fin 3 → ℝ := ![u 0,u 1,1-u 0-u 1]
def law (u : U) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u 0-u 2-u 3,u 2,u 3;u 2,u 1-u 2-u 4,u 4;u 3,u 4,1-u 0-u 1-u 3-u 4]
def test : Fin 3 → ℝ := ![1/2,4,1]
def avg (u : U) := ∑ i, mass u i * test i
def invAvg (u : U) := ∑ i, mass u i / test i
def mom (u : U) := test ⬝ᵥ (law u *ᵥ test)
def region : Set U := {u | (∀ i, 0 < mass u i) ∧ (∀ i j, 0 < law u i j) ∧
    law u 0 0 + law u 1 1 < 2*law u 0 1 ∧ 0 < invAvg u ∧ 0 < avg u ∧
    1 < avg u * invAvg u ∧ mom u * invAvg u < avg u}

theorem isOpen_region : IsOpen region := by
  have m (i) : Continuous (fun u => mass u i) := by
    fin_cases i <;> simp [mass] <;> fun_prop
  have l (i j) : Continuous (fun u => law u i j) := by
    fin_cases i <;> fin_cases j <;> simp [law] <;> fun_prop
  have a : Continuous avg := by unfold avg; fun_prop
  have b : Continuous invAvg := by unfold invAvg; fun_prop
  have c : Continuous mom := by unfold mom dotProduct mulVec; simp only [dotProduct]; fun_prop
  have h : IsOpen {u | ∀ i, 0 < mass u i} := by
    rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (m i)
  have k : IsOpen {u | ∀ i j, 0 < law u i j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (l i j)
  exact h.inter (k.inter ((isOpen_lt ((l 0 0).add (l 1 1)) (continuous_const.mul (l 0 1))).inter
    ((isOpen_lt continuous_const b).inter ((isOpen_lt continuous_const a).inter
      ((isOpen_lt continuous_const (a.mul b)).inter (isOpen_lt (c.mul b) a))))))

theorem contains : inputs chain ∈ region := by
  have a : inputs chain 0 = 1002/3013 := rfl
  have b : inputs chain 1 = 1004/3013 := rfl
  have l : inputs chain 2 = 1000/3013 := by
    change (1002:ℝ)/3013*(1000/1002) = _
    norm_num
  have m : inputs chain 3 = 1/3013 := by
    change (1002:ℝ)/3013*(1/1002) = _
    norm_num
  have n : inputs chain 4 = 2/3013 := by
    change (1004:ℝ)/3013*(2/1004) = _
    norm_num
  unfold region
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [mass,a,b,cons_val_two]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [law,a,b,l,m,n,cons_val_two]
  · norm_num [avg,invAvg,mom,law,mass,test,dotProduct,mulVec,Fin.sum_univ_succ,a,b,l,m,n,cons_val_two]

def realize (u : U) (h : u ∈ region) : Reversible 3 where
  π := mass u
  P := Matrix.of fun i j => law u i j / mass u i
  positive := h.1
  total := by simp [mass,Fin.sum_univ_succ]
  nonneg := fun i j => div_nonneg (h.2.1 i j).le (h.1 i).le
  stochastic := by
    intro i
    simp only [Matrix.of_apply,← Finset.sum_div]
    rw [div_eq_iff (h.1 i).ne',one_mul]
    fin_cases i <;> simp [law,mass,Fin.sum_univ_succ]
  balance := by
    intro i j
    simp only [Matrix.of_apply,mul_div_cancel₀ _ (h.1 _).ne']
    fin_cases i <;> fin_cases j <;> rfl

theorem joint (u : U) (h : u ∈ region) : (realize u h).H = law u := by
  ext i j
  exact mul_div_cancel₀ _ (h.1 i).ne'

theorem coords (u : U) (h : u ∈ region) : inputs (realize u h) = u := by
  unfold inputs
  rw [joint]
  funext i
  fin_cases i <;> rfl

theorem low (u : U) (h : u ∈ region) : (realize u h).negativePart < -1 := by
  let D := realize u h
  obtain ⟨_,_,_,r,a,b,c⟩ := show u ∈ region from h
  have v := D.minimum_valid test (by intro i; fin_cases i <;> norm_num [test])
  have mv : D.moment test = mom u := by unfold moment D; rw [joint]; rfl
  rw [cov,loss,harmonic,mv] at v
  change D.negativePart * (avg u * (avg u - 1 / invAvg u)) ≤ mom u - avg u ^ 2 at v
  have loss : 0 < avg u * (avg u - 1 / invAvg u) :=
    mul_pos a (sub_pos.mpr ((div_lt_iff₀ r).mpr b))
  apply lt_of_mul_lt_mul_right _ loss.le
  apply lt_of_le_of_lt v
  have k := (lt_div_iff₀ r).mpr c
  rw [mul_sub,mul_one_div]
  linarith

theorem interior (u : U) (h : u ∈ region) :
    let D := realize u h
    (∀ i j, 0 < D.H i j) ∧ ¬ D.H.PosSemidef ∧ D.negativePart < -1 ∧
    D.negativePart ∉ D.tangentRoots ∪ D.faceRoots ∧
    ∃ g, D.septic g = 0 ∧ D.mean g = 0 ∧ D.second g = 1 ∧ D.third g ≠ 0 ∧
      (∀ i, g i < D.recoveryMean g) ∧ D.critical D.negativePart (D.recover g) := by
  let D := realize u h
  have ind : ¬ D.H.PosSemidef := by
    intro hp
    have t := hp.dotProduct_mulVec_nonneg ![(1:ℝ),-1,0]
    rw [show D.H = law u from joint u h] at t
    have j : law u 1 0 = law u 0 1 := rfl
    simp [dotProduct,mulVec,Fin.sum_univ_succ,j] at t
    linarith only [h.2.2.1,t]
  have z : D.negativePart ∉ D.tangentRoots ∪ D.faceRoots :=
    fun e => (not_lt_of_ge (D.endpoint_floor e)) (low u h)
  exact ⟨by rw [joint]; exact h.2.1,ind,low u h,z,Or.resolve_left (D.septic_formula ind).1 z⟩
end
end PositiveRegion
