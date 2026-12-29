import ContactMinor
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2200000
abbrev Mask := Seven → Bool
variable {K : Type} [CommRing K]
def weight (e : Mask) (i : Seven) : K := if e i then 1 else -1
def exceptProd (z : Seven → K) (i : Seven) (x : K) :=
  ∏ j ∈ univ.erase i, (x-z j)
def denom (z : Seven → K) := ∏ i, exceptProd z i (z i)
def basis (z : Seven → K) (i : Seven) (x : K) :=
  (∏ j ∈ univ.erase i, exceptProd z j (z j))*exceptProd z i x
def interp (z b : Seven → K) (e : Mask) (x : K) :=
  ∑ i, weight e i * b i * basis z i x

theorem interpAt (z b : Seven → K) (e : Mask) (i : Seven) :
    interp z b e (z i) = weight e i * b i * denom z := by
  rw [interp,sum_eq_single i]
  · rw [basis,denom,prod_erase_mul _ _ (mem_univ i)]
  · intro j _ nej
    have v : exceptProd z j (z i) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨Ne.symm nej,mem_univ i⟩) (sub_self _)
    rw [basis,v,mul_zero,mul_zero]
  · simp

theorem mapOmit {L : Type} [CommRing L] (f : K →+* L) (z : Seven → K)
    (i : Seven) (x : K) : f (exceptProd z i x) = exceptProd (f ∘ z) i (f x) := by
  simp only [exceptProd,map_prod,map_sub,Function.comp_apply]

theorem mapDenom {L : Type} [CommRing L] (f : K →+* L) (z : Seven → K) :
    f (denom z) = denom (f ∘ z) := by
  simp only [denom,map_prod,mapOmit,Function.comp_apply]

theorem mapInterp {L : Type} [CommRing L] (f : K →+* L) (z b : Seven → K)
    (e : Mask) (x : K) : f (interp z b e x) = interp (f ∘ z) (f ∘ b) e (f x) := by
  simp only [interp,map_sum,basis,map_mul,map_prod,mapOmit,Function.comp_apply,weight,
    apply_ite f,map_one,map_neg]

theorem obstructionScale (a b r d : Vec K) (h : K) :
    obstruction a b r (fun i => h*d i) h = h^3*obstruction a b r d 1 := by
  let F := functional (a*a) (a*b) (a*r)
  have m (k : Fin 5) (v : Vec K) (c : K) : F k (fun i => c*v i) = c*F k v := by
    unfold F functional
    ring
  have s : a*(fun i => h*d i) = (fun i => h*(a*d) i) := by
    funext i
    simp only [Pi.mul_apply]
    ring
  have u : (fun i => (h*d i)^2-h^2*b i^2) =
      (fun i => h^2*(d i^2-(1:K)^2*b i^2)) := by funext i; ring
  let w : Vec K := fun i => d i^2-(1:K)^2*b i^2
  unfold obstruction
  dsimp only
  unfold F at m
  rw [s,u,m 3 (a*d) h,m 4 w (h^2),m 4 (a*d) h,m 3 w (h^2)]
  unfold w
  ring
#print axioms obstructionScale
end
end TraceSeven.Contact
