import ContactFrame
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2400000
abbrev Vec (K : Type) := Fin 5 → K
variable {K : Type} [CommRing K]

def minor (x y z : Vec K) (i j k : Fin 5) :=
  x i*(y j*z k-y k*z j)-x j*(y i*z k-y k*z i)+x k*(y i*z j-y j*z i)
def functional (x y z : Vec K) (k : Fin 5) (l : Vec K) :=
  minor x y z 1 2 k*l 0-minor x y z 0 2 k*l 1+
  minor x y z 0 1 k*l 2-minor x y z 0 1 2*l k
def obstruction (a b r d : Vec K) (h : K) :=
  let F := functional (a*a) (a*b) (a*r)
  let s := a*d
  let u : Vec K := fun i => d i^2-h^2*b i^2
  F 3 s*F 4 u-F 4 s*F 3 u

theorem functionalZero (x y z : Vec K) (k : Fin 5) :
    functional x y z k x = 0 ∧ functional x y z k y = 0 ∧ functional x y z k z = 0 := by
  unfold functional minor
  constructor
  · ring
  constructor <;> ring

theorem functionalLin (x y z s u : Vec K) (k : Fin 5) (l m n t : K)
    (e : ∀ i, u i = l*x i+m*y i+n*z i+t*s i) :
    functional x y z k u = t*functional x y z k s := by
  obtain ⟨a,b,c⟩ := functionalZero x y z k
  unfold functional at *
  simp only [e]
  linear_combination l*a+m*b+n*c

theorem obstructionZero (a b r d : Vec K) (h l m n t : K)
    (e : ∀ i, d i^2-h^2*b i^2 =
      l*(a i*a i)+m*(a i*b i)+n*(a i*r i)+t*(a i*d i)) :
    obstruction a b r d h = 0 := by
  let u : Vec K := fun i => d i^2-h^2*b i^2
  have z (k) := functionalLin (a*a) (a*b) (a*r) (a*d) u k l m n t e
  unfold obstruction
  dsimp only
  rw [z 3,z 4]
  ring

theorem obstructionMap {L : Type} [CommRing L] (f : K →+* L)
    (a b r d : Vec K) (h : K) :
    f (obstruction a b r d h) = obstruction (f ∘ a) (f ∘ b) (f ∘ r) (f ∘ d) (f h) := by
  simp only [obstruction,functional,minor,Pi.mul_apply,map_sub,map_add,map_mul,map_pow,
    Function.comp_apply]
#print axioms obstructionZero
end
end TraceSeven.Contact
