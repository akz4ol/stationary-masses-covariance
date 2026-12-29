import ContactInterpolation
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type} [CommRing K]
def active : Finset Mask := univ.filter fun e => ¬∀ i, e i = e 0
def sites (K : Type) [CommRing K] : Vec K := ![0,1,3,6,7]
def atom (a b r : K[X]) (z : Seven → K) (e : Mask) :=
  obstruction (fun i => a.eval (sites K i)) (fun i => b.eval (sites K i))
    (fun i => r.eval (sites K i))
    (fun i => interp z (fun j => b.eval (z j)) e (sites K i)) (denom z)
def witness (a b r : K[X]) (z : Seven → K) :=
  denom z * (∏ i, b.eval (z i)) * ∏ e ∈ active, atom a b r z e
variable {L : Type} [CommRing L]
theorem sitesMap (f : K →+* L) (i : Fin 5) : f (sites K i) = sites L i := by
  fin_cases i <;> simp [sites,map_ofNat]
theorem atomMap (f : K →+* L) (a b r : K[X]) (z : Seven → K) (e : Mask) :
    f (atom a b r z e) = atom (a.map f) (b.map f) (r.map f) (f ∘ z) e := by
  simp only [atom,obstructionMap,Function.comp_def,mapInterp,mapDenom,
    ← Polynomial.eval_map_apply,sitesMap]
theorem witnessMap (f : K →+* L) (a b r : K[X]) (z : Seven → K) :
    f (witness a b r z) = witness (a.map f) (b.map f) (r.map f) (f ∘ z) := by
  simp only [witness,map_mul,map_prod,mapDenom,atomMap,Function.comp_apply,
    Polynomial.eval_map_apply]
#print axioms witnessMap
end
end TraceSeven.Contact
