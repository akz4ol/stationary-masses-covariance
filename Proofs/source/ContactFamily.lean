import ContactSafe
import ContactSlice
open Polynomial FixedMass
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
abbrev MassRing := Polynomial (Polynomial ℤ)
abbrev Param := Polynomial MassRing
def firstMass : Param := C (C X)
def secondMass : Param := C X
def thirdMass : Param := 1-firstMass-secondMass
def family (x y z : Param) : Param[X] :=
  GenericSeven.chart ![firstMass,secondMass,firstMass*secondMass+x,
    firstMass*thirdMass+y,secondMass*thirdMass+z]
def p₀ := family 1 0 0
def q₀ := family 0 1 0
def r₀ := family 0 0 1
def pencil : Param[X] := p₀ + C X*q₀
variable {K : Type} [Field K]
def atFirst (a : K) := eval₂RingHom (Int.castRingHom K) a
def atMass (a b : K) := eval₂RingHom (atFirst a) b
def atSlope (a b t : K) := eval₂RingHom (atMass a b) t
theorem familyMap (a b t : K) (x y z : Param) :
    (family x y z).map (atSlope a b t) =
      P a b (1-a-b) (atSlope a b t x) (atSlope a b t y) (atSlope a b t z) := by
  unfold family P
  refine (GenericSeven.maps ![firstMass,secondMass,firstMass*secondMass+x,
    firstMass*thirdMass+y,secondMass*thirdMass+z] (atSlope a b t)).trans ?_
  congr 1
  funext i
  fin_cases i <;> simp [firstMass,secondMass,thirdMass,atSlope,atMass,atFirst]
def p (a b : K) := P a b (1-a-b) 1 0 0
def q (a b : K) := P a b (1-a-b) 0 1 0
def r (a b : K) := P a b (1-a-b) 0 0 1
theorem pMap (a b t : K) : p₀.map (atSlope a b t) = p a b := by
  rw [p₀,familyMap,map_one,map_zero]; rfl
theorem qMap (a b t : K) : q₀.map (atSlope a b t) = q a b := by
  rw [q₀,familyMap,map_one,map_zero]; rfl
theorem rMap (a b t : K) : r₀.map (atSlope a b t) = r a b := by
  rw [r₀,familyMap,map_one,map_zero]; rfl
theorem pencilMap (a b t : K) :
    pencil.map (atSlope a b t) = p a b + C t*q a b := by
  rw [pencil,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,pMap,qMap]
  simp [atSlope]
theorem specialise (a b t : K) (g : Param) :
    atSlope a b t g = (g.map (atMass a b)).eval t := by rw [eval_map]; rfl
#print axioms pencilMap
end
end TraceSeven.Contact
