import ContactMinor
import ContactCheck
open TraceSeven.Contact
namespace TraceSeven.Check
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
def av : Vec K := ![8,32,18,31,6]
def bv : Vec K := ![32,6,0,23,31]
def rv : Vec K := ![7,20,19,19,16]
def nodes : Fin 7 → K := ![2,4,5,15,28,30,36]
def points : Vec K := ![0,1,3,6,7]
def vals : Fin 7 → K := ![8,9,2,18,10,6,27]

theorem identify (d : Vec K) : Contact.obstruction av bv rv d 1 = test d := by
  let x := av*av
  let y := av*bv
  let z := av*rv
  have h : minor x y z 1 2 3 = 23 ∧ -minor x y z 0 2 3 = 36 ∧
      minor x y z 0 1 3 = 7 ∧ -minor x y z 0 1 2 = 15 ∧
      minor x y z 1 2 4 = 0 ∧ -minor x y z 0 2 4 = 19 ∧
      minor x y z 0 1 4 = 10 := by decide +kernel
  obtain ⟨a,b,c,j,e,f,g⟩ := h
  have l (u : Vec K) : functional x y z 3 u = 23*u 0+36*u 1+7*u 2+15*u 3 := by
    unfold functional
    rw [sub_eq_add_neg,sub_eq_add_neg,← neg_mul,← neg_mul,a,b,c,j]
  have m (u : Vec K) : functional x y z 4 u = 19*u 1+10*u 2+15*u 4 := by
    unfold functional
    rw [sub_eq_add_neg,sub_eq_add_neg,← neg_mul,← neg_mul,e,f,g,j,zero_mul,zero_add]
  unfold Contact.obstruction
  dsimp only
  rw [l,m,m,l]
  simp [test,av,bv]

theorem testNonzero (e : Bits) (n : ¬∀ i, e i = e 0) :
    Contact.obstruction av bv rv (sample e) 1 ≠ 0 := by
  rw [identify]; exact nonzero e n
#print axioms testNonzero
end TraceSeven.Check
