import ArchDet
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
open Matrix Finset
namespace HeightDet
variable {I S : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1200000
theorem smallKernel (v : S → I → ℤ) {B : ℤ} (pos : 1 ≤ B) (bd : ∀ s i, |v s i| ≤ B)
    (c : I → ℚ) (ne : c ≠ 0) (rel : ∀ s, ∑ i, (v s i : ℚ) * c i = 0) :
    ∃ w : I → ℤ, w ≠ 0 ∧ (∀ i, |w i| ≤ (Nat.factorial (Fintype.card I) : ℤ)*B^Fintype.card I) ∧
      ∀ s, ∑ i, v s i * w i = 0 := by
  classical
  let good (T : Finset I) := ∃ M : Matrix I I ℤ, M.det ≠ 0 ∧ (∀ i j, |M i j| ≤ B) ∧
    ∀ i ∈ T, ∃ s, M i = v s
  have init : good ∅ := by
    refine ⟨1,by simp,fun i j => ?_,by simp⟩
    rw [Matrix.one_apply]
    split <;> simp <;> omega
  obtain ⟨T,hT,big⟩ := exists_max_image (univ.filter good) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  obtain ⟨M,nz,b,m⟩ := (mem_filter.mp hT).2
  obtain ⟨j,hj⟩ : ∃ j, j ∉ T := by
    by_contra! all
    let A := (Int.castRingHom ℚ).mapMatrix M
    have na : A.det ≠ 0 := by
      unfold A
      rw [← RingHom.map_det]
      simpa using nz
    apply ne
    apply Matrix.eq_zero_of_mulVec_eq_zero na
    funext i
    obtain ⟨s,e⟩ := m i (all i)
    change ∑ k, (M i k : ℚ) * c k = 0
    rw [e]
    exact rel s
  have upd (x : I → ℤ) (h : ∀ i, |x i| ≤ B) : ∀ i k, |M.updateRow j x i k| ≤ B := by
    intro i k
    by_cases e : i = j
    · rw [e,updateRow_self]; exact h k
    rw [updateRow_ne e]; exact b i k
  have zero (s : S) : (M.updateRow j (v s)).det = 0 := by
    by_contra z
    have g : good (insert j T) := by
      refine ⟨_,z,upd _ (bd s),fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨s,updateRow_self⟩
      rw [updateRow_ne (show i ≠ j from fun e => hj (e ▸ h))]
      exact m i h
    have l := big _ (mem_filter.mpr ⟨mem_univ _,g⟩)
    rw [card_insert_of_notMem hj] at l
    omega
  let f : (I → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => (M.updateRow j x).det
      map_add' := det_updateRow_add M j
      map_smul' := det_updateRow_smul M j }
  let e (i : I) := (1 : Matrix I I ℤ) i
  have exp (x : I → ℤ) : ∑ i, x i * f (e i) = f x := by
    have h : (∑ i, x i • e i) = x := by
      funext k
      simp [Finset.sum_apply,e,Matrix.one_apply]
    conv_rhs => rw [← h,map_sum]
    exact sum_congr rfl fun i _ => (f.map_smul _ _).symm
  refine ⟨fun i => f (e i),?_,?_,fun s => (exp _).trans (zero s)⟩
  · intro h
    have z := exp (M j)
    change _ = (M.updateRow j (M j)).det at z
    rw [updateRow_eq_self] at z
    apply nz
    exact z.symm.trans (sum_eq_zero (fun i _ => by rw [show f (e i) = 0 from congrFun h i,mul_zero]))
  intro i
  have h : ∀ k, |e i k| ≤ B := by
    intro k
    simp only [e,Matrix.one_apply]
    split <;> simp <;> omega
  change |(M.updateRow j (e i)).det| ≤ _
  simpa using arch _ (fun _ => B) (upd _ h)
#print axioms smallKernel
end HeightDet
