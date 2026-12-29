import Prime11
import Prime13
import Family
open Polynomial GenericSeven
namespace HilbertLocal
noncomputable section
set_option maxHeartbeats 4000000
def base : Fin 5 → ℤ := ![10,58,97,4,110]
def proto (R : Type) [CommRing R] : Fin 5 → R := Int.castRingHom R ∘ base

theorem residue11  : chart (proto (ZMod 11)) = HilbertEleven.reduced := by
  have h : (11 : (ZMod 11)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 11)[X] 11
  have e : proto (ZMod 11) = ![10,58,97,4,110] := by
    funext i
    fin_cases i <;> norm_num [proto,base]
  rw [e]
  simp [chart,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,HilbertEleven.reduced,map_ofNat]
  linear_combination ((185027061390176859545) + (-645371095163963649273)*X^1 + (-128447368465588867637)*X^2 + (3583374574473924180200)*X^3 + (-6609216117218802398891)*X^4 + (5432942715026039369454)*X^5 + (-2151087200711764834073)*X^6 + (332762740008447210709)*X^7)*h

theorem residue13 {K : Type} [Field K] [CharP K 13] : chart (proto K) = pattern K := by
  have h : (13 : K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero K[X] 13
  have e : proto K = ![10,58,97,4,110] := by
    funext i
    fin_cases i <;> norm_num [proto,base]
  rw [e]
  simp [chart,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,pattern,quad,map_ofNat]
  linear_combination ((156561359637841958520) + (-546083234369507703792)*X^1 + (-108686234855498272136)*X^2 + (3032086178401012767528)*X^3 + (-5592413637646678952774)*X^4 + (4597105374252802543358)*X^5 + (-1820150708294570244213)*X^6 + (281568472314839947523)*X^7)*h

theorem monic11 : HilbertEleven.reduced.Monic := by unfold HilbertEleven.reduced; monicity!
theorem deg11 : HilbertEleven.reduced.natDegree = 7 := by unfold HilbertEleven.reduced; compute_degree!
theorem monic13 {K : Type} [Field K] : (pattern K).Monic := by
  unfold pattern quad
  monicity!
theorem deg13 {K : Type} [Field K] : (pattern K).natDegree = 7 := by
  unfold pattern quad
  compute_degree!
end
end HilbertLocal
