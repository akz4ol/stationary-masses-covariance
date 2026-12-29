import PhyLean.Septic

/-! Check Descartes interval certificates by mapping an interval to the positive ray. -/
namespace PhyLean
open Set
noncomputable section

def Isolates (p : ℝ → ℝ) (a b : ℝ) := ∃! x, x ∈ Ioo a b ∧ p x = 0

theorem ray_map {a b x : ℝ} (l : a < x) (r : x < b) :
    0 < (x-a)/(b-x) ∧ (a+b*((x-a)/(b-x)))/(1+(x-a)/(b-x)) = x := by
  have h := sub_pos.mpr r
  have t := div_pos (sub_pos.mpr l) h
  refine ⟨t,(div_eq_iff (by positivity)).mpr ?_⟩
  field_simp
  ring

theorem ray_isolation {p : ℝ → ℝ} {a b : ℝ} (hp : Continuous p) (hab : a < b)
    (e : p a*p b < 0) {F G : ℝ → ℝ}
    (inc : ∀ x y, 0 < x → x < y → F x < F y)
    (dec : ∀ x y, 0 < x → x < y → G y ≤ G x)
    (z : ∀ t : ℝ, 0 < t → p ((a+b*t)/(1+t)) = 0 → F t = G t) :
    Isolates p a b := by
  obtain ⟨x,hx,u⟩ : ∃ x ∈ Ioo a b, p x = 0 := by
    rcases mul_neg_iff.mp e with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Ioo' hab.le hp.continuousOn ⟨r,l⟩
    · exact intermediate_value_Ioo hab.le hp.continuousOn ⟨l,r⟩
  have order {v w : ℝ} (hv : v ∈ Ioo a b) (hw : w ∈ Ioo a b)
      (pv : p v = 0) (pw : p w = 0) : ¬ v < w := by
    intro h
    obtain ⟨v0,ev⟩ := ray_map hv.1 hv.2
    obtain ⟨w0,ew⟩ := ray_map hw.1 hw.2
    have lt : (v-a)/(b-v) < (w-a)/(b-w) := by
      rw [div_lt_div_iff₀ (sub_pos.mpr hv.2) (sub_pos.mpr hw.2)]
      linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hab)]
    have i := inc _ _ v0 lt
    rw [z _ v0 (by rw [ev,pv]),z _ w0 (by rw [ew,pw])] at i
    exact i.not_ge (dec _ _ v0 lt)
  refine ⟨x,⟨hx,u⟩,?_⟩
  rintro y ⟨hy,v⟩
  exact le_antisymm (not_lt.mp (order hx hy u v)) (not_lt.mp (order hy hx v u))
end
end PhyLean
