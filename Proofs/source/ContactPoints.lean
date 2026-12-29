import ContactPath
open Polynomial NormCount Finset
namespace TraceSeven.Contact
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {i : Idx} {H : ℕ} {t : Axis} {q : Code}
def horizontal (t : Axis) (v : Pair) := match t with
  | none => v.2
  | some _ => v.1
def turn (i : Idx) (t : Axis) (q : Code) (v : Pair) :=
  q.v*Zc i-q.w*right t (Xc i v.1) (Yc i v.2)

theorem pointInj (p : i.1 ≠ 0) (n : q.w ≠ 0) {v u : Pair}
    (a : incident i t q v) (b : incident i t q u)
    (e : horizontal t v = horizontal t u)
    (g : (0 ≤ turn i t q v) ↔ (0 ≤ turn i t q u)) : v = u := by
  have j : left t (Xc i v.1) (Yc i v.2) = left t (Xc i u.1) (Yc i u.2) := by
    cases t <;> simp only [horizontal,left] at e ⊢ <;> rw [e]
  have l : (turn i t q v)^2 = (turn i t q u)^2 := by
    unfold incident onCurve at a b
    rw [j] at a
    exact a.symm.trans b
  have h : turn i t q v = turn i t q u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp l with z|z
    · exact z
    by_cases x : 0 ≤ turn i t q v
    · linarith [g.mp x]
    linarith [mt g.mpr x]
  unfold turn at h
  have m := mul_left_cancel₀ n (sub_right_inj.mp h)
  have nz : (i.1:ℚ) ≠ 0 := by exact_mod_cast p
  cases t with
  | none =>
    change v.2 = u.2 at e
    change Xc i v.1 = Xc i u.1 at m
    unfold Xc at m
    exact Prod.ext (Int.cast_injective (α := ℚ) ((div_left_inj' nz).mp (sub_left_inj.mp m))) e
  | some k =>
    change v.1 = u.1 at e
    change Yc i v.2-k*Xc i v.1 = Yc i u.2-k*Xc i u.1 at m
    rw [e] at m
    have y := sub_left_inj.mp m
    unfold Yc at y
    exact Prod.ext e (Int.cast_injective (α := ℚ) ((div_left_inj' nz).mp (sub_left_inj.mp y)))

def arcPoints (H : ℕ) (i : Idx) (t : Axis) (q : Code) :=
  (square H).filter (incident i t q)

theorem arcBound (p : i.1 ≠ 0) (n : q.w ≠ 0) :
    (arcPoints H i t q).card ≤ (H+1)*2 := by
  have sz : ((interval H) ×ˢ (univ : Finset Bool)).card = (H+1)*2 := by
    rw [card_product,intervalSize,card_univ,Fintype.card_bool]
  rw [← sz]
  apply card_le_card_of_injOn (fun v => (horizontal t v,decide (0 ≤ turn i t q v)))
  · intro v hv
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hv).1
    exact mem_product.mpr ⟨by cases t; exact y; exact x,mem_univ _⟩
  intro v hv u hu eq
  exact pointInj p n (mem_filter.mp hv).2 (mem_filter.mp hu).2 (congrArg Prod.fst eq)
    (by simpa using congrArg Prod.snd eq)
#print axioms arcBound
end
end TraceSeven.Contact
