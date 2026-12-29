import Mathlib.Data.ZMod.Basic
import PathChart
import Mathlib.Tactic.FinCases
namespace TraceSeven.Check
abbrev K := ZMod 37
abbrev Bits := Fin 7 → Bool
def sign (b : Bool) : K := if b then 1 else -1
def lin (e : Bits) (a b c d f g h : K) : K :=
  sign (e 0)*a + sign (e 1)*b + sign (e 2)*c + sign (e 3)*d +
  sign (e 4)*f + sign (e 5)*g + sign (e 6)*h

def sample (e : Bits) : Fin 5 → K :=
  ![lin e 23 10 19 9 10 8 35,lin e 36 4 21 28 36 28 33,
    lin e 26 16 19 23 3 20 22,lin e 4 15 25 35 14 11 24,lin e 19 27 6 30 10 3 16]

def test (d : Fin 5 → K) : K :=
  let s := 23*(8*d 0)+36*(32*d 1)+7*(18*d 2)+15*(31*d 3)
  let t := 19*(32*d 1)+10*(18*d 2)+15*(6*d 4)
  let u := 23*((d 0)^2-32^2)+36*((d 1)^2-6^2)+7*((d 2)^2)+15*((d 3)^2-23^2)
  let v := 19*((d 1)^2-6^2)+10*((d 2)^2)+15*((d 4)^2-31^2)
  s*v-t*u

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem verified : ∀ a b c d e f g : Bool, test (sample ![a,b,c,d,e,f,g]) = 0 →
    a=b ∧ a=c ∧ a=d ∧ a=e ∧ a=f ∧ a=g := by
  decide +kernel

theorem nonzero (e : Bits) (h : ¬∀ i, e i = e 0) : test (sample e) ≠ 0 := by
  intro z
  have t : ![e 0,e 1,e 2,e 3,e 4,e 5,e 6] = e := by funext i; fin_cases i <;> rfl
  rw [← t] at z
  obtain ⟨a,b,c,d,f,g⟩ := verified _ _ _ _ _ _ _ z
  apply h
  intro i
  fin_cases i <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm | exact f.symm | exact g.symm
#print axioms nonzero
end TraceSeven.Check
