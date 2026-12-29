import AxisPatch
open Polynomial Finset
namespace HeightDet
noncomputable section
set_option maxHeartbeats 1600000

theorem Axes.lineBound {d : ℕ} {F : Q2} (h : Axes F d) : LineBound F (d+d) := by
  intro φ x y
  have l (i : ℕ) : (φ (C (F.coeff i))).natDegree ≤ d := by
    rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (h.size i)),map_sum,map_sum]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [map_mul,map_pow,map_mul,map_pow]
    rw [show φ (C (C ((F.coeff i).coeff j))) = C ((F.coeff i).coeff j) from scalarMap φ C _]
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_pow_le.trans
    have t := mem_range.mp hj
    nlinarith
  conv_lhs => rw [as_sum_range_C_mul_X_pow' F (Nat.lt_succ_of_le h.snd),map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [map_mul,map_pow]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add (l i)
  apply natDegree_pow_le.trans
  have t := mem_range.mp hi
  nlinarith

def slide (r : ℤ) := putXY (C X + (r:Q2)*X) X

theorem undo (r : ℤ) (F : Q2) : slide (-r) (slide r F) = F := by
  have w : (slide (-r)).comp (slide r) = RingHom.id Q2 := by
    apply pairExt <;> simp only [RingHom.comp_apply,slide,putX,putY,map_add,map_mul,map_intCast,
      Int.cast_neg,RingHom.id_apply]
    ring
  exact DFunLike.congr_fun w F

def slideEquiv (r : ℤ) : Q2 ≃+* Q2 :=
  { slide r with
    invFun := slide (-r)
    left_inv := undo r
    right_inv := fun F => by simpa using undo (-r) F }

theorem slideComponent {d : ℕ} {F : Q2} (h : Component F d) (r : ℤ) :
    Component (slide r F) (d+d) := by
  refine ⟨(MulEquiv.irreducible_iff (slideEquiv r)).mpr h.irr,LineBound.axes ?_⟩
  intro φ x y
  apply h.bounds.lineBound (φ.comp (slide r))
  · simp only [RingHom.comp_apply,slide,putX,map_add,map_mul,map_intCast]
    apply (natDegree_add_le _ _).trans
    apply max_le x
    apply natDegree_mul_le.trans
    simpa using y
  simpa [slide,putY] using y

theorem slideEval (r x y : ℤ) (F : Q2) :
    ratPair (x-r*y) y (slide r F) = ratPair x y F := by
  have e : (ratPair (x-r*y) y).comp (slide r) = ratPair x y := by
    apply pairExt <;> simp [slide,putX,putY,ratPair]
  exact DFunLike.congr_fun e F
end
end HeightDet
