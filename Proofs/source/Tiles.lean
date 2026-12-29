import LocalCurve
open Polynomial Finset
namespace HeightDet
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

abbrev Tile (p : ℕ) := (ZMod p × ZMod p) × ZMod p
def residue (p : ℕ) (x y z : ℤ) : Tile p := ((x,y),z)
def reduced (P : Bi[X]) (r : ZMod p × ZMod p) := P.map (bindXY r.1 r.2)
def simple (P : Bi[X]) (t : Tile p) :=
  (reduced P t.1).eval t.2 = 0 ∧ (reduced P t.1).derivative.eval t.2 ≠ 0
def tiles (P : Bi[X]) (p : ℕ) [Fact p.Prime] : Finset (Tile p) :=
  univ.filter (simple P)

theorem fewTiles (P : Bi[X]) :
    (tiles P p).card ≤ p^2 * P.natDegree := by
  let S (r : ZMod p × ZMod p) := (reduced P r).roots.toFinset
  have h : tiles P p ⊆ univ.biUnion fun r => (S r).image fun s => (r,s) := by
    intro t ht
    obtain ⟨a,b⟩ := (mem_filter.mp ht).2
    have nz : reduced P t.1 ≠ 0 := by
      intro e
      simp [e] at b
    exact mem_biUnion.mpr ⟨t.1,mem_univ _,mem_image.mpr
      ⟨t.2,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr a),rfl⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r : ZMod p × ZMod p, P.natDegree := by
      apply sum_le_sum
      intro r _
      exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans natDegree_map_le))
    _ = _ := by simp [ZMod.card,sq]

theorem reduceXY (P : Bi[X]) (x y : ℤ) :
    (fiber P x y).map (Int.castRingHom (ZMod p)) = reduced P ((x:ZMod p),y) := by
  rw [fiber,Polynomial.map_map,reduced]
  congr 1
  apply bindUnique
  · have a : atPair x y (C X) = x := by
      change eval₂ (evalRingHom x) y (C X) = x
      rw [eval₂_C]; exact eval_X
    rw [RingHom.comp_apply,a,bindX]; rfl
  · rw [RingHom.comp_apply,show atPair x y X = y from eval₂_X _ _,bindY]; rfl

theorem inTiles {P : Bi[X]} {x y z : ℤ} (h : (fiber P x y).eval z = 0)
    (g : (((fiber P x y).derivative.eval z : ℤ) : ZMod p) ≠ 0) :
    residue p x y z ∈ tiles P p := by
  have a := eval_map_apply (Int.castRingHom (ZMod p)) (p := fiber P x y) z
  have b := eval_map_apply (Int.castRingHom (ZMod p)) (p := (fiber P x y).derivative) z
  rw [reduceXY,h,map_zero] at a
  rw [← derivative_map,reduceXY] at b
  exact mem_filter.mpr ⟨mem_univ _,a,b.trans_ne g⟩

theorem residueDiv {x : ℤ} {r : ZMod p} (e : (x : ZMod p) = r) :
    (p:ℤ) ∣ x - (r.val:ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [e]

theorem tileInv {P : Bi[X]} {t : Tile p} (h : t ∈ tiles P p)
    {x y z : ℤ} (e : residue p x y z = t) :
    (((((reduced P t.1).derivative.eval t.2)⁻¹).val : ℤ) : ZMod p) *
      (((fiber P x y).derivative.eval z : ℤ) : ZMod p) = 1 := by
  subst t
  have b := eval_map_apply (Int.castRingHom (ZMod p)) (p := (fiber P x y).derivative) z
  rw [← derivative_map,reduceXY] at b
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (congrArg (fun v => _ * v) b.symm).trans
    (inv_mul_cancel₀ (mem_filter.mp h).2.2)
end
end HeightDet
