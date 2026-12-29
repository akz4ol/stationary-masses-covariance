import AxisCover
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {F G : Q2} {d : ℕ}

theorem crossBound (h : Component F d) (pos : F.natDegree ≠ 0) (b : Axes G d)
    (cop : ¬ F ∣ G) (S : Finset (ℤ × ℤ))
    (roots : ∀ u ∈ S, ratPair u.1 u.2 F = 0 ∧ ratPair u.1 u.2 G = 0) :
    S.card ≤ (d+d)*d*d := by
  let R := resultant F G
  have nz : R ≠ 0 := by
    intro e
    have w := congrArg inc e
    rw [show R = resultant F G from rfl,← resultant_map_map,map_zero,
      ← natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X])) F,
      ← natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X])) G] at w
    exact cop ((h.irr.isPrimitive pos).dvd_of_fraction_map_dvd_fraction_map
      ((h.irred pos).dvd_iff_not_isCoprime.mpr (resultant_eq_zero_iff.mp w).2))
  have deg : R.natDegree ≤ (d+d)*d :=
    (ySize F G d h.bounds.size b.size).trans (Nat.mul_le_mul_right _
      (Nat.add_le_add h.bounds.snd b.snd))
  let T := R.roots.toFinset
  let U (x : ℚ) := (F.map (evalRingHom x)).roots.toFinset.image fun y => (x,y)
  let f (u : ℤ × ℤ) := ((u.1:ℚ),(u.2:ℚ))
  have sub : S.image f ⊆ T.biUnion U := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨l,r⟩ := roots v hv
    refine mem_biUnion.mpr ⟨v.1,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr
      (resultantRoot pos l r)),mem_image.mpr ⟨v.2,Multiset.mem_toFinset.mpr
        ((mem_roots (h.noVertical pos v.1)).mpr ?_),rfl⟩⟩
    rw [IsRoot.def,eval_map]
    exact l
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    simpa [f] using e
  have t : T.card ≤ (d+d)*d := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg)
  rw [← card_image_of_injective S inj]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ d (fun x _ => card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans h.bounds.snd))))).trans
  exact Nat.mul_le_mul_right _ t
end
end HeightDet
