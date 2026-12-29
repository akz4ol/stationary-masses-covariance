import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ComputeDegree

open Polynomial
namespace HilbertEleven
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem exclude {K : Type} [Field K] [CharP K 11] (x : K)
    (h : (5) + (3)*x^1 + (7)*x^2 + (1)*x^4 + (6)*x^5 + (3)*x^6 + (1)*x^7 = 0)
    (k : ℕ) (a : 1 ≤ k) (b : k ≤ 3) (e : x^(11^k) = x) : False := by
  have p : (11 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 11
  have h1 : x^(11^1) = (8) + (3)*x^2 + (5)*x^3 + (2)*x^5 + (4)*x^6 := by
    linear_combination ((5) + (8)*x^1 + (3)*x^2 + (8)*x^3 + (1)*x^4)*h + ((-3) + (-5)*x^1 + (-7)*x^2 + (-10)*x^3 + (-5)*x^4 + (-9)*x^5 + (-7)*x^6 + (-5)*x^7 + (-6)*x^8 + (-3)*x^9 + (-1)*x^10)*p
  have h2 : x^(11^2) = (5) + (6)*x^1 + (1)*x^2 + (9)*x^3 + (8)*x^4 + (10)*x^5 + (10)*x^6 := by
    rw [pow_succ (11:ℕ) 1,pow_mul,h1,← frobenius_def]
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rw [frobenius_def,show x^11 = _ from h1]
    linear_combination ((3) + (8)*x^1 + (9)*x^2 + (9)*x^3 + (1)*x^5 + (7)*x^6 + (10)*x^7 + (1)*x^8 + (9)*x^9 + (5)*x^11 + (5)*x^13 + (2)*x^15 + (4)*x^16 + (4)*x^17 + (9)*x^18 + (4)*x^19 + (6)*x^20 + (2)*x^21 + (1)*x^22 + (4)*x^23 + (3)*x^24 + (1)*x^25 + (10)*x^26 + (8)*x^27 + (5)*x^29)*h + ((101532) + (-5)*x^1 + (225919)*x^2 + (376533)*x^3 + (209546)*x^4 + (849126)*x^5 + (987016)*x^6 + (797853)*x^7 + (1917444)*x^8 + (1811220)*x^9 + (1684558)*x^10 + (2978395)*x^11 + (2543786)*x^12 + (2409988)*x^13 + (3491168)*x^14 + (2738916)*x^15 + (2533793)*x^16 + (3162814)*x^17 + (2315100)*x^18 + (2027308)*x^19 + (2248854)*x^20 + (1522610)*x^21 + (1241860)*x^22 + (1249779)*x^23 + (779395)*x^24 + (577777)*x^25 + (533081)*x^26 + (299255)*x^27 + (196294)*x^28 + (168717)*x^29 + (83708)*x^30 + (44953)*x^31 + (36019)*x^32 + (14891)*x^33 + (5582)*x^34 + (4467)*x^35 + (1489)*x^36)*p
  have h3 : x^(11^3) = (2) + (3)*x^1 + (2)*x^2 + (2)*x^3 + (10)*x^5 + (2)*x^6 := by
    rw [pow_succ (11:ℕ) 2,pow_mul,h2,← frobenius_def]
    simp only [map_add,map_mul,map_pow,map_ofNat,map_one]
    rw [frobenius_def,show x^11 = _ from h1]
    linear_combination ((9) + (5)*x^1 + (10)*x^2 + (5)*x^3 + (5)*x^4 + (1)*x^5 + (8)*x^6 + (7)*x^7 + (2)*x^8 + (3)*x^9 + (5)*x^10 + (1)*x^13 + (7)*x^14 + (6)*x^15 + (2)*x^16 + (6)*x^17 + (2)*x^18 + (6)*x^19 + (10)*x^20 + (6)*x^21 + (4)*x^23 + (2)*x^24 + (8)*x^25 + (3)*x^26 + (9)*x^27 + (7)*x^29)*h + ((271506) + (-5)*x^1 + (596992)*x^2 + (994998)*x^3 + (547262)*x^4 + (2222234)*x^5 + (2583899)*x^6 + (2068208)*x^7 + (4980112)*x^8 + (4698399)*x^9 + (4337824)*x^10 + (7681023)*x^11 + (6549986)*x^12 + (6169381)*x^13 + (8946974)*x^14 + (7005373)*x^15 + (6451277)*x^16 + (8059724)*x^17 + (5888713)*x^18 + (5136997)*x^19 + (5701790)*x^20 + (3853629)*x^21 + (3133194)*x^22 + (3154836)*x^23 + (1964688)*x^24 + (1452320)*x^25 + (1340425)*x^26 + (751638)*x^27 + (491920)*x^28 + (422970)*x^29 + (209738)*x^30 + (112398)*x^31 + (90059)*x^32 + (37233)*x^33 + (13959)*x^34 + (11169)*x^35 + (3723)*x^36)*p
  interval_cases k
  · rw [h1] at e
    apply one_ne_zero (α := K)
    linear_combination ((9)*x^1 + (3)*x^2 + (4)*x^4 + (2)*x^5)*h + ((7) + (9)*x^1 + (7)*x^2 + (2)*x^3 + (2)*x^4 + (6)*x^5 + (5)*x^6)*e + ((-5) + (-10)*x^1 + (-10)*x^2 + (-13)*x^3 + (-11)*x^4 + (-12)*x^5 + (-17)*x^6 + (-12)*x^7 + (-9)*x^8 + (-6)*x^9 + (-4)*x^10 + (-4)*x^11 + (-2)*x^12)*p
  · rw [h2] at e
    apply one_ne_zero (α := K)
    linear_combination ((10) + (6)*x^2 + (9)*x^3 + (8)*x^4 + (2)*x^5)*h + ((10) + (6)*x^1 + (5)*x^2 + (5)*x^3 + (5)*x^4 + (1)*x^5 + (2)*x^6)*e + ((-9) + (-10)*x^1 + (-15)*x^2 + (-19)*x^3 + (-28)*x^4 + (-35)*x^5 + (-33)*x^6 + (-25)*x^7 + (-21)*x^8 + (-19)*x^9 + (-11)*x^10 + (-4)*x^11 + (-2)*x^12)*p
  · rw [h3] at e
    apply one_ne_zero (α := K)
    linear_combination ((5) + (10)*x^1 + (7)*x^2 + (1)*x^3 + (7)*x^4)*h + ((10) + (7)*x^1 + (10)*x^2 + (2)*x^3 + (1)*x^4 + (2)*x^5)*e + ((-4) + (-9)*x^1 + (-14)*x^2 + (-14)*x^3 + (-12)*x^4 + (-18)*x^5 + (-21)*x^6 + (-18)*x^7 + (-8)*x^8 + (-6)*x^9 + (-4)*x^10 + (-1)*x^11)*p

def reduced : (ZMod 11)[X] := (5) + (3)*X^1 + (7)*X^2 + (1)*X^4 + (6)*X^5 + (3)*X^6 + (1)*X^7

theorem irreducible11 : Irreducible reduced := by
  have hm : reduced.Monic := by unfold reduced; monicity!
  have nd : reduced.natDegree = 7 := by unfold reduced; compute_degree!
  have ne : reduced ≠ 1 := by intro e; simp [e] at nd
  rw [hm.irreducible_iff_lt_natDegree_lt ne]
  intro q mq h d
  rw [nd,Finset.mem_Ioc] at h
  have nu : ¬ IsUnit q := fun e => h.1.ne (natDegree_eq_zero_of_isUnit e).symm
  obtain ⟨g,hg,u⟩ := WfDvdMonoid.exists_irreducible_factor nu mq.ne_zero
  let : Fact (Irreducible g) := ⟨hg⟩
  let x := AdjoinRoot.root g
  have ev : aeval x reduced = 0 := by
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
    exact dvd_trans u d
  have j := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl g.natDegree)
  have r := (AdjoinRoot.mk_eq_zero (f := g)).mpr j
  rw [← AdjoinRoot.aeval_eq,map_sub,map_pow,aeval_X,Nat.card_eq_fintype_card,ZMod.card] at r
  have : CharP (AdjoinRoot g) 11 := charP_of_injective_algebraMap' (ZMod 11) 11
  refine exclude x ?_ g.natDegree hg.natDegree_pos
    ((natDegree_le_of_dvd u mq.ne_zero).trans h.2) (sub_eq_zero.mp r)
  simpa only [reduced,map_add,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ev

#print axioms irreducible11
end
end HilbertEleven
