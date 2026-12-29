import ManyCurve
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical

theorem lineEval (F : Bi) (x y : ℤ) :
    ratPair x y (rationalize F) = (((line F x).eval y : ℤ) : ℚ) := by
  have e := DFunLike.congr_fun (ratXY x y) F
  rw [RingHom.comp_apply,RingHom.comp_apply] at e
  rw [e,line,eval_map]
  rfl

theorem diffRat (F : Bi) :
    derivative (rationalize F) = rationalize (derivative F) := by
  have e : rationalize = Polynomial.mapRingHom
      (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    apply bindUnique
    · rw [rationalize,bindX]
      simp
    · rw [rationalize,bindY]
      simp
  rw [e]; exact derivative_map _ _

def criticalCost (F : Bi) (d : ℕ) :=
  ((rationalize F).natDegree + (rationalize F).derivative.natDegree)*d*F.natDegree

theorem critical {F : Bi} {d n : ℕ} (ok : LargeCurve F d)
    (S : Finset (ℤ × ℤ)) (good : ∀ u ∈ S, goodPoint F n u)
    (vertical : ∀ u ∈ S, line F u.1 ≠ 0) (sing : ∀ u ∈ S, dy F u = 0) :
    S.card ≤ criticalCost F d := by
  let G := rationalize F
  let R := resultant G G.derivative
  have nd : G.natDegree ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) ok.high)
  have nz : R ≠ 0 := coprimeCut ok.irr (natDegree_derivative_lt nd) (derivative_ne_zero.mpr nd)
  have ds (i : ℕ) : (G.derivative.coeff i).natDegree ≤ d := by
    rw [coeff_derivative,← Nat.cast_succ]
    apply natDegree_mul_le.trans
    rw [natDegree_natCast,add_zero]
    exact ok.size _
  have deg := ySize G G.derivative d ok.size ds
  have ev (u) (h : u ∈ S) : (u.1:ℚ) ∈ R.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).mpr
    apply resultantRoot (y := u.2) nd
    · rw [show G = rationalize F from rfl,lineEval,(good _ h).1,Int.cast_zero]
    · have z := sing _ h
      rw [dy,line,derivative_map] at z
      rw [show G = rationalize F from rfl,diffRat,lineEval,line,z,Int.cast_zero]
  let T := S.image Prod.fst
  have t : T.card ≤ R.natDegree := by
    have sub : T.image (fun x : ℤ => (x:ℚ)) ⊆ R.roots.toFinset := by
      intro x h
      obtain ⟨a,m,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp m
      exact ev _ hu
    have e := card_le_card sub
    rw [card_image_of_injective _ Int.cast_injective] at e
    exact e.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have sub : S ⊆ T.biUnion fun x => (line F x).roots.toFinset.image fun y => (x,y) := by
    intro u h
    exact mem_biUnion.mpr ⟨u.1,mem_image_of_mem Prod.fst h,mem_image.mpr
      ⟨u.2,Multiset.mem_toFinset.mpr ((mem_roots (vertical u h)).mpr (good u h).1),rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ F.natDegree (fun x _ =>
    card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)))).trans
  exact Nat.mul_le_mul_right _ (t.trans deg)

theorem curveCount {F : Bi} {d n A : ℕ} (ok : LargeCurve F d)
    (hn : Nat.factorial 72 ≤ n)
    (S : Finset (ℤ × ℤ)) (good : ∀ u ∈ S, goodPoint F n u)
    (vertical : ∀ u ∈ S, line F u.1 ≠ 0)
    (heightBound : ∀ u ∈ S, (dy F u).natAbs ≤ n^A) :
    S.card ≤ (curveCost F d A + criticalCost F d) * n^4 := by
  let T := S.filter fun u => dy F u ≠ 0
  let U := S.filter fun u => dy F u = 0
  have sub : S ⊆ T ∪ U := by
    intro u h
    by_cases z : dy F u = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨h,z⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h,z⟩)
  have t := smoothCount (A := A) ok hn T (fun u h => good u (mem_filter.mp h).1)
    (fun u h => ⟨(mem_filter.mp h).2,heightBound u (mem_filter.mp h).1⟩)
  have v := critical ok U (fun u h => good u (mem_filter.mp h).1)
    (fun u h => vertical u (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  rw [add_mul]
  have pos := (Nat.factorial_pos 72).trans_le hn
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add t (v.trans (Nat.le_mul_of_pos_right _ (by positivity)))))
#print axioms curveCount
end
end HeightDet
