import ConicSplit
import RectCross
import ShearCount
open HeightDet NormCount Finset Polynomial
namespace HeightDet
noncomputable section
set_option maxHeartbeats 1800000

def affineEq (l : Straight) : Q2 :=
  C (C (l.a:ℚ)*X-C (l.c:ℚ)) + C (C (l.b:ℚ))*X

theorem affineAt (l : Straight) (p : Pair) :
    ratPair p.1 p.2 (affineEq l) = 0 ↔ l.on p := by
  have w : ratPair p.1 p.2 (affineEq l) =
      ((l.a*p.1+l.b*p.2-l.c:ℤ):ℚ) := by
    simp only [affineEq,map_add,map_mul,ratPair,coe_eval₂RingHom,eval₂_C,eval₂_X,
      coe_evalRingHom,eval_sub,eval_mul,eval_X,eval_C]
    push_cast
    ring
  rw [w,Int.cast_eq_zero,sub_eq_zero,Straight.on]

theorem affineSize (l : Straight) : Axes (affineEq l) 2 := by
  apply LineBound.axes
  intro φ x y
  have e (r : ℚ) : φ (C (C r)) = C r := scalarMap φ C r
  unfold affineEq
  rw [map_sub,map_mul,map_add,map_sub,map_mul,map_mul,e,e,e]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by omega)) (by simp)
  exact (natDegree_C_mul_le _ _).trans (by omega)

theorem crossBoth {F G : Q2} (h : Component F 2) (b : Axes G 2)
    (cop : ¬F ∣ G) (S : Finset Pair)
    (roots : ∀ u ∈ S, ratPair u.1 u.2 F = 0 ∧ ratPair u.1 u.2 G = 0) :
    S.card ≤ 16 := by
  by_cases z : F.natDegree = 0
  · have p := weightPos h.irr.ne_zero h.irr.not_isUnit
    rw [weight2,z,add_zero] at p
    have a : Component (exchange F) 2 :=
      ⟨(MulEquiv.irreducible_iff exEquiv).mpr h.irr,by rw [exchTwice]; omega,h.bounds.fst⟩
    have u : Axes (exchange G) 2 := ⟨by rw [exchTwice]; exact b.snd,b.fst⟩
    have v : ¬exchange F ∣ exchange G := by
      intro dv
      exact cop (by simpa only [exchTwice] using map_dvd exchange dv)
    rw [← card_image_of_injective S Prod.swap_injective]
    apply crossBound a p.ne' u v
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact ⟨(exEval _ _ _).trans (roots w hw).1,(exEval _ _ _).trans (roots w hw).2⟩
  exact crossBound h z b cop S roots

theorem oneLine {F : Q2} (h : Component F 2) (S : Finset Pair) (many : 32 < S.card)
    (pts : ∀ u ∈ S, ratPair u.1 u.2 F = 0)
    (r s : Straight) (l : ∀ u ∈ S, r.on u ∨ s.on u) :
    ∃ t : Straight, ∀ u : Pair, ratPair u.1 u.2 F = 0 → t.on u := by
  classical
  by_contra! no
  have small (a : Straight) : (S.filter a.on).card ≤ 16 := by
    obtain ⟨u,z,n⟩ := no a
    have nd : ¬ F ∣ affineEq a := by
      rintro ⟨b,e⟩
      apply n
      rw [← affineAt,e,map_mul,z,zero_mul]
    apply crossBoth h (affineSize a) nd
    exact fun p hp => ⟨pts p (mem_filter.mp hp).1,(affineAt _ _).mpr (mem_filter.mp hp).2⟩
  have sub : S ⊆ S.filter r.on ∪ S.filter s.on := by
    intro p hp
    exact mem_union.mpr ((l p hp).imp (fun a => mem_filter.mpr ⟨hp,a⟩)
      (fun a => mem_filter.mpr ⟨hp,a⟩))
  exact many.not_ge ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (small r) (small s))))
#print axioms oneLine
end
end HeightDet
