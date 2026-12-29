import CurveSize
open Polynomial
namespace HeightDet
noncomputable section
variable {R : Type} [CommRing R]
def bindXY (x y : R) : Bi →+* R :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom R) x) y

theorem bindX (x y : R) : bindXY x y (C X) = x := by
  unfold bindXY
  rw [coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_X]

theorem bindY (x y : R) : bindXY x y X = y := eval₂_X _ _

theorem bindUnique (f g : Bi →+* R) (a : f (C X) = g (C X)) (b : f X = g X) :
    f = g := by
  apply Polynomial.ringHom_ext' _ b
  exact Polynomial.ringHom_ext' (Subsingleton.elim _ _) a

def translate (r t : ℤ) : Bi →+* Bi := bindXY ((C X : Bi) + (r:Bi)) (X+(t:Bi))

theorem shifted (x y r t : ℤ) :
    (atPair x y).comp (translate r t) = atPair (x+r) (y+t) := by
  have a (x y : ℤ) : atPair x y (C X) = x := by
    change eval₂ (evalRingHom x) y (C X) = x
    rw [eval₂_C]; exact eval_X
  have b (x y : ℤ) : atPair x y X = y := eval₂_X _ _
  apply bindUnique <;> simp only [RingHom.comp_apply,translate,bindX,bindY,map_add,
    map_intCast,Int.cast_id,a,b]

def rationalize : Bi →+* Q2 := bindXY (C X) X

theorem ratXY (x y : ℤ) : (ratPair x y).comp rationalize =
    (Int.castRingHom ℚ).comp (atPair x y) := by
  apply bindUnique
  · rw [RingHom.comp_apply,rationalize,bindX,RingHom.comp_apply]
    have e : ratPair x y (C X) = (x:ℚ) := by
      change eval₂ (evalRingHom (x:ℚ)) (y:ℚ) (C X) = _
      rw [eval₂_C]; exact eval_X
    have a : atPair x y (C X) = x := by
      change eval₂ (evalRingHom x) y (C X) = x
      rw [eval₂_C]; exact eval_X
    rw [e,a]; rfl
  · rw [RingHom.comp_apply,rationalize,bindY,RingHom.comp_apply,
       show ratPair x y X = (y:ℚ) from eval₂_X _ _,show atPair x y X = y from eval₂_X _ _]
    rfl

def LineBound (G : Q2) (d : ℕ) :=
  ∀ φ : Q2 →+* ℚ[X], (φ (C X)).natDegree ≤ 1 → (φ X).natDegree ≤ 1 →
    (φ G).natDegree ≤ d

theorem cutBound {P : Q2[X]} {d D : ℕ} (h : ∀ i, LineBound (P.coeff i) d)
    (c : Rows D → ℚ) : LineBound (cut P c) ((P.natDegree+6)*max d D) := by
  intro φ a b
  have f := resSize φ P (relation c) (max d D)
    (fun i => (h i φ a b).trans (le_max_left _ _))
    (fun i => (relationSize φ a b c i).trans (le_max_right _ _))
  exact f.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (relDeg c) _))
end
end HeightDet
