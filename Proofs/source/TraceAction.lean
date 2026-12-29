import TraceBase
import SubsetOrbit
open Polynomial Finset
namespace TraceSeven
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E]
structure Full (F : Type) [Field F] [Algebra F E] (z : Seven → E) : Prop where
  distinct : Function.Injective z
  permute : ∀ g : G, ∃ σ : E ≃ₐ[F] E, ∀ i, σ (z i) = z (g i)

theorem separate {z : Seven → E} (h : Full F z) {s t : Finset Seven}
    (d : s.card = t.card) (small : s.card ≤ 3) (a : value z s = value z t) : s = t := by
  have lt : (s ∪ t).card < (univ : Finset Seven).card := by
    rw [card_univ,Fintype.card_fin]
    have := card_union_le s t
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card lt
  rw [mem_union,not_or] at hj
  apply eq_of_subset_of_card_le _ d.ge
  intro i hi
  by_contra ni
  obtain ⟨σ,m⟩ := h.permute (Equiv.swap i j)
  have fix (u : Finset Seven) (hu : i ∉ u) (hv : j ∉ u) :
      σ (value z u) = value z u := by
    rw [value,map_sum]
    apply sum_congr rfl
    intro k hk
    rw [m,Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)]
  have e := fix t ni hj.2
  rw [← a,show value z s = z i + value z (s.erase i) from
      (add_sum_erase s z hi).symm,map_add,fix _ (notMem_erase _ _) (by simp [hj.1]),
      m,Equiv.swap_apply_left] at e
  exact hj.1 (h.distinct (add_right_cancel e) |>.symm ▸ hi)
end
end TraceSeven
