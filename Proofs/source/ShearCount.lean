import Diagonal
import RectCount
open Polynomial Finset
namespace HeightDet
noncomputable section
set_option maxHeartbeats 1800000

def exEquiv : Q2 ≃+* Q2 :=
  { exchange with invFun := exchange, left_inv := exchTwice, right_inv := exchTwice }

theorem exEval (x y : ℤ) (F : Q2) :
    ratPair y x (exchange F) = ratPair x y F := by
  have e : (ratPair y x).comp exchange = ratPair x y := by
    apply pairExt <;> simp [exchX,exchY,ratPair]
  exact DFunLike.congr_fun e F

def fullCost (d : ℕ) := rectangleCost (d+d) * 2^4

theorem highCount {n d : ℕ} {F : Q2} (h : Component F d) (hi : ¬quad F)
    (hn : startCurve (d+d) ≤ n) (S : Finset (ℤ × ℤ))
    (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11 ∧ ratPair u.1 u.2 F = 0) :
    S.card ≤ fullCost d * n^4 := by
  have big : startCurve (d+d) ≤ 2*n := by omega
  have wide : (n:ℤ)^11+(n:ℤ)^11 ≤ ((↑(2*n):ℤ))^11 := by
    rw [Nat.cast_mul,mul_pow]
    norm_num
    linarith [show 0 ≤ (n:ℤ)^11 by positivity]
  have w : (n:ℤ)^11 ≤ ((↑(2*n):ℤ))^11 := by linarith [show 0 ≤ (n:ℤ)^11 by positivity]
  rw [fullCost,mul_assoc,← mul_pow]
  by_cases a : 3 ≤ F.natDegree
  · refine rectCount (F := F) ⟨h.irr,h.bounds.fst.trans (by omega),
      h.bounds.snd.trans (by omega)⟩ a big S ?_
    intro u hu
    obtain ⟨x,y,z⟩ := pts u hu
    exact ⟨x.trans w,y.trans w,z⟩
  by_cases b : 3 ≤ (exchange F).natDegree
  · have r : Component (exchange F) (d+d) := by
      refine ⟨(MulEquiv.irreducible_iff exEquiv).mpr h.irr,?_,h.bounds.fst.trans (by omega)⟩
      rw [exchTwice]; exact h.bounds.snd.trans (by omega)
    rw [← card_image_of_injective S Prod.swap_injective]
    apply rectCount r b big
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨x,y,z⟩ := pts u hu
    exact ⟨y.trans w,x.trans w,(exEval _ _ _).trans z⟩
  obtain ⟨r,hr,high⟩ : ∃ r : ℤ, |r| = 1 ∧ 3 ≤ (slide r F).natDegree := by
    by_contra! no
    exact hi (quadOfLow ⟨by omega,by omega⟩ (Nat.le_of_lt_succ (no 1 (by simp)))
      (Nat.le_of_lt_succ (no (-1) (by simp))))
  let f (u : ℤ × ℤ) := (u.1-r*u.2,u.2)
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    simp only [f,Prod.mk.injEq] at e
    obtain ⟨e,rfl⟩ := e
    simp_all only [sub_left_inj]
  rw [← card_image_of_injective S inj]
  apply rectCount (slideComponent h r) high big
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨x,y,z⟩ := pts u hu
  refine ⟨?_,y.trans w,(slideEval _ _ _ _).trans z⟩
  apply (abs_sub _ _).trans
  rw [abs_mul,hr,one_mul]
  exact (add_le_add x y).trans wide
#print axioms highCount
end
end HeightDet
