import TraceUnscale
import LiftTotal
open Polynomial HeightDet HeightDet.LiftWeight NormCount
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
abbrev JField := FractionRing ℚ[X]
def along (w : Arc) : Q2 →+* JField :=
  HeightDet.inc.comp (plug (toQ (coord w.x w.a w.b)) (toQ (coord w.y w.c w.d)))
def pathMap (i : Idx) (w : Arc) :=
  (along w).comp (proj i.1 i.2.1 i.2.2.1 i.2.2.2)
def septic (i : Idx) (w : Arc) := GenericSeven.universal.map (pathMap i w)

theorem alongEq (P : Bi[X]) (w : Arc) :
    (rationalize (restrictP P w)).map HeightDet.inc = (rat P).map (along w) := by
  have a : rationalize (restrictP P w) = (rat P).map
      (plug (toQ (coord w.x w.a w.b)) (toQ (coord w.y w.c w.d))) := by
    rw [rationalMap,restrictP,Polynomial.map_map,changeRing,← Polynomial.map_map]
    rfl
  rw [a,Polynomial.map_map]; rfl

theorem scaledPath {g : Grid[X]} {i : Idx} {k : ℕ} (h : GridModel (family k) g)
    (p : i.1 ≠ 0) (w : Arc) (d : (septic i w).natDegree = 7) :
    ∃ t : JField, t ≠ 0 ∧
      (rationalize (restrictP (input g i) w)).map HeightDet.inc =
        (normalized k (septic i w)).scaleRoots t := by
  obtain ⟨s,b,e⟩ := planeEq h p
  refine ⟨along w (q s),((isUnit_iff_ne_zero.mpr b).map q |>.map (along w)).ne_zero,?_⟩
  rw [alongEq,input,e,map_scaleRoots _ _ _ (by
    rw [((famMon k).map _).leadingCoeff,map_one]; exact one_ne_zero),Polynomial.map_map]
  rw [septic,← transportEq k (pathMap i w) d]
  rfl

theorem markedSeptic {g : Grid[X]} {i : Idx} {k b : ℕ} {j y : ℤ} {w : Arc}
    (h : GridModel (family k) g) (p : i.1 ≠ 0) (pos : 0 < k) (ks : k ≤ 3) (bs : b ≤ 3)
    (a : marked (rationalize (restrictP (input g i) w)) b j y)
    (v : (line (restrictP (input g i) w) j).derivative.eval y ≠ 0)
    (d : (septic i w).natDegree = 7) : ¬Irreducible (septic i w) := by
  let U := restrictP (input g i) w
  obtain ⟨G,irr,dv,ng,l,z⟩ := a
  have pr := irr.isPrimitive ng.ne'
  have ir : Irreducible (G.map HeightDet.inc) :=
    pr.irreducible_iff_irreducible_map_fraction_map.mp irr
  have deg : (G.map HeightDet.inc).natDegree ≤ 2 :=
    natDegree_map_le.trans (show G.natDegree ≤ 2 by omega)
  obtain ⟨t,nz,e⟩ := scaledPath h p w d
  apply scaledObstruction nz d pos ks ir deg
  · rw [← e]
    exact map_dvd (Polynomial.mapRingHom HeightDet.inc) dv
  intro x
  rw [← e,derivative_map] at x
  have r : G ∣ (rationalize U).derivative :=
    pr.dvd_of_fraction_map_dvd_fraction_map x
  obtain ⟨Q,f⟩ := r
  have g : ratPair j y (rationalize U).derivative = 0 := by rw [f,map_mul,z,zero_mul]
  rw [diffRat,lineEval,line,Int.cast_eq_zero] at g
  rw [line,derivative_map] at v
  exact v g
#print axioms markedSeptic
end
end TraceSeven
