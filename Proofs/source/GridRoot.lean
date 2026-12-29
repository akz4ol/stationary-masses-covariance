import GridSlice
import TraceCount
open Polynomial HeightDet HeightCount
namespace TraceSeven
noncomputable section
set_option maxHeartbeats 2200000

theorem intSimple {p : ℤ[X]} (m : p.Monic) {x : ℚ}
    (r : (p.map (Int.castRingHom ℚ)).eval x = 0)
    (s : (p.map (Int.castRingHom ℚ)).derivative.eval x ≠ 0) :
    ∃ z : ℤ, p.eval z = 0 ∧ p.derivative.eval z ≠ 0 := by
  have h : IsIntegral ℤ x := ⟨p,m,by rw [eval_map] at r; exact r⟩
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  have e : Int.castRingHom ℚ z = x := hz
  rw [← e,eval_map_apply] at r
  rw [← e,derivative_map,eval_map_apply] at s
  exact ⟨z,by simpa using r,fun w => s (by rw [w,map_zero])⟩

def tuple (d a b n : ℕ) (x y : ℤ) : Point :=
  ![a/(d:ℚ),b/(d:ℚ),x/(d:ℚ),y/(d:ℚ),n/(d:ℚ)]

theorem tupleMap (d a b n : ℕ) (x y : ℤ) :
    (ratPair x y).comp (proj d a b n) = atQ (tuple d a b n x y) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [proj,slice,q,ratPair,atQ]
  intro i
  fin_cases i <;> simp [proj,slice,q,ratPair,atQ,tuple,div_eq_mul_inv] <;> ring

theorem gridRoot {g : Grid[X]} {k d a b n : ℕ} {x y : ℤ}
    (h : GridModel (family k) g) (hd : d ≠ 0) (r : simpleAt k (tuple d a b n x y)) :
    ∃ z : ℤ, (fiber (g.map (plane d a b n)) x y).eval z = 0 ∧
      (fiber (g.map (plane d a b n)) x y).derivative.eval z ≠ 0 := by
  obtain ⟨t,ht,w⟩ := planeEq h hd
  obtain ⟨v,hv,sv⟩ := r
  have e : (fiber (g.map (plane d a b n)) x y).map (Int.castRingHom ℚ) =
      (special (family k) (tuple d a b n x y)).scaleRoots t := by
    rw [fiber,Polynomial.map_map,← ratXY,← Polynomial.map_map]
    change (rat (g.map (plane d a b n))).map (ratPair x y) = _
    rw [w,map_scaleRoots _ _ _ (by rw [((famMon k).map _).leadingCoeff,map_one]; exact one_ne_zero),
      Polynomial.map_map,tupleMap,special]
    simp [q,ratPair]
  have m : (fiber (g.map (plane d a b n)) x y).Monic := (h.1.map _).map _
  have i := scaleSimple ht hv sv
  rw [← e] at i
  exact intSimple m i.1 i.2
#print axioms gridRoot
end
end TraceSeven
