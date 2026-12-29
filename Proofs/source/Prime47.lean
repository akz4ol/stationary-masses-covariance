import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ComputeDegree

open Polynomial
namespace SepticProof
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
instance : Fact (Nat.Prime 47) := ⟨by decide⟩

theorem exclude {K : Type} [Field K] [CharP K 47] (x : K)
    (h : (23) + (19)*x^1 + (11)*x^2 + (41)*x^3 + (30)*x^4 + (10)*x^5 + (34)*x^6 + (1)*x^7 = 0)
    (k : ℕ) (a : 1 ≤ k) (b : k ≤ 3) (e : x^(47^k) = x) : False := by
  have p : (47 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 47
  have h1 : x^(47^1) = (27) + (19)*x^1 + (34)*x^2 + (21)*x^3 + (30)*x^4 + (16)*x^5 + (44)*x^6 := by
    linear_combination ((7) + (22)*x^1 + (24)*x^2 + (38)*x^3 + (26)*x^4 + (20)*x^5 + (30)*x^6 + (39)*x^7 + (23)*x^8 + (37)*x^9 + (36)*x^10 + (7)*x^11 + (13)*x^12 + (15)*x^13 + (3)*x^14 + (42)*x^15 + (36)*x^16 + (16)*x^17 + (18)*x^18 + (7)*x^20 + (33)*x^21 + (29)*x^22 + (21)*x^23 + (37)*x^24 + (10)*x^25 + (11)*x^26 + (15)*x^27 + (12)*x^28 + (2)*x^29 + (6)*x^30 + (28)*x^31 + (46)*x^32 + (28)*x^33 + (25)*x^34 + (13)*x^35 + (22)*x^36 + (27)*x^37 + (18)*x^38 + (13)*x^39 + (1)*x^40)*h + ((-4) + (-14)*x^1 + (-23)*x^2 + (-40)*x^3 + (-58)*x^4 + (-66)*x^5 + (-88)*x^6 + (-104)*x^7 + (-94)*x^8 + (-109)*x^9 + (-115)*x^10 + (-93)*x^11 + (-95)*x^12 + (-103)*x^13 + (-65)*x^14 + (-76)*x^15 + (-85)*x^16 + (-53)*x^17 + (-75)*x^18 + (-81)*x^19 + (-56)*x^20 + (-83)*x^21 + (-71)*x^22 + (-52)*x^23 + (-80)*x^24 + (-73)*x^25 + (-67)*x^26 + (-90)*x^27 + (-73)*x^28 + (-49)*x^29 + (-56)*x^30 + (-47)*x^31 + (-56)*x^32 + (-59)*x^33 + (-72)*x^34 + (-84)*x^35 + (-86)*x^36 + (-95)*x^37 + (-92)*x^38 + (-74)*x^39 + (-69)*x^40 + (-51)*x^41 + (-45)*x^42 + (-33)*x^43 + (-17)*x^44 + (-10)*x^45 + (-1)*x^46)*p
  have h2 : x^(47^2) = (37) + (34)*x^1 + (7)*x^2 + (10)*x^3 + (29)*x^4 + (11)*x^5 + (23)*x^6 := by
    rw [pow_succ (47:ℕ) 1,pow_mul,h1,← frobenius_def]
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rw [frobenius_def,show x^47 = _ from h1]
    linear_combination ((31) + (25)*x^1 + (27)*x^2 + (32)*x^3 + (30)*x^4 + (7)*x^5 + (41)*x^6 + (36)*x^7 + (7)*x^8 + (24)*x^9 + (2)*x^10 + (26)*x^11 + (42)*x^12 + (31)*x^13 + (14)*x^14 + (10)*x^15 + (36)*x^16 + (18)*x^17 + (24)*x^18 + (38)*x^19 + (30)*x^20 + (38)*x^21 + (32)*x^22 + (35)*x^23 + (32)*x^24 + (26)*x^25 + (21)*x^26 + (5)*x^28 + (22)*x^29)*h + ((367924791) + (1549525356)*x^1 + (5492111873)*x^2 + (13990046692)*x^3 + (32169585689)*x^4 + (63508828990)*x^5 + (118788595742)*x^6 + (201809231756)*x^7 + (329297779740)*x^8 + (499330049270)*x^9 + (730809776041)*x^10 + (1006745205237)*x^11 + (1347329914471)*x^12 + (1709772051894)*x^13 + (2114137397969)*x^14 + (2488006237646)*x^15 + (2857870849231)*x^16 + (3131117436338)*x^17 + (3358030293472)*x^18 + (3433426049580)*x^19 + (3440574821989)*x^20 + (3280475173988)*x^21 + (3070072938600)*x^22 + (2724475791633)*x^23 + (2380735144225)*x^24 + (1955410345515)*x^25 + (1585372383242)*x^26 + (1194990536321)*x^27 + (894047777928)*x^28 + (610107739208)*x^29 + (418203487702)*x^30 + (249428400661)*x^31 + (152763287296)*x^32 + (76513472235)*x^33 + (41264144550)*x^34 + (14821407009)*x^35 + (6793144886)*x^36)*p
  have h3 : x^(47^3) = (13) + (2)*x^1 + (15)*x^2 + (16)*x^3 + (44)*x^4 + (5)*x^5 + (12)*x^6 := by
    rw [pow_succ (47:ℕ) 2,pow_mul,h2,← frobenius_def]
    simp only [map_add,map_mul,map_pow,map_ofNat]
    rw [frobenius_def,show x^47 = _ from h1]
    linear_combination ((32) + (40)*x^1 + (15)*x^2 + (27)*x^4 + (6)*x^5 + (18)*x^6 + (34)*x^7 + (8)*x^8 + (6)*x^9 + (39)*x^10 + (12)*x^11 + (42)*x^12 + (25)*x^13 + (15)*x^14 + (21)*x^15 + (22)*x^16 + (29)*x^17 + (44)*x^18 + (30)*x^19 + (3)*x^20 + (2)*x^21 + (13)*x^22 + (41)*x^23 + (21)*x^24 + (20)*x^25 + (27)*x^26 + (40)*x^28 + (35)*x^29)*h + ((193279216) + (813233897)*x^1 + (2881133400)*x^2 + (7335454366)*x^3 + (16862257645)*x^4 + (33278490524)*x^5 + (62232269836)*x^6 + (105701770474)*x^7 + (172448421752)*x^8 + (261443534133)*x^9 + (382590175566)*x^10 + (526965740732)*x^11 + (705159557636)*x^12 + (894736961379)*x^13 + (1106235234795)*x^14 + (1301717660566)*x^15 + (1495101128031)*x^16 + (1637890652588)*x^17 + (1756463472675)*x^18 + (1795744607583)*x^19 + (1799370942977)*x^20 + (1715510582912)*x^21 + (1605397579515)*x^22 + (1424584613363)*x^23 + (1244797445466)*x^24 + (1022349034405)*x^25 + (828854065871)*x^26 + (624726538241)*x^27 + (467386925041)*x^28 + (318936773833)*x^29 + (218615619158)*x^30 + (130383027572)*x^31 + (79853536485)*x^32 + (39995678645)*x^33 + (21569893710)*x^34 + (7747553646)*x^35 + (3550962099)*x^36)*p
  interval_cases k
  · rw [h1] at e
    apply one_ne_zero (α := K)
    linear_combination ((23) + (1)*x^1 + (12)*x^2 + (42)*x^3 + (1)*x^4 + (41)*x^5)*h + ((17) + (43)*x^1 + (1)*x^2 + (23)*x^3 + (1)*x^4 + (45)*x^6)*e + ((-21) + (-41)*x^1 + (-41)*x^2 + (-98)*x^3 + (-76)*x^4 + (-97)*x^5 + (-146)*x^6 + (-114)*x^7 + (-96)*x^8 + (-99)*x^9 + (-40)*x^10 + (-45)*x^11 + (-43)*x^12)*p
  · rw [h2] at e
    apply one_ne_zero (α := K)
    linear_combination ((32) + (28)*x^1 + (17)*x^2 + (31)*x^3 + (27)*x^4 + (41)*x^5)*h + ((3) + (27)*x^1 + (26)*x^2 + (2)*x^3 + (35)*x^4 + (40)*x^5 + (35)*x^6)*e + ((-18) + (-50)*x^1 + (-67)*x^2 + (-81)*x^3 + (-115)*x^4 + (-157)*x^5 + (-175)*x^6 + (-136)*x^7 + (-121)*x^8 + (-96)*x^9 + (-77)*x^10 + (-58)*x^11 + (-18)*x^12)*p
  · rw [h3] at e
    apply one_ne_zero (α := K)
    linear_combination ((22) + (30)*x^2 + (38)*x^3 + (17)*x^4 + (22)*x^5)*h + ((19) + (17)*x^1 + (28)*x^2 + (13)*x^3 + (27)*x^4 + (16)*x^5 + (6)*x^6)*e + ((-16) + (-14)*x^1 + (-34)*x^2 + (-66)*x^3 + (-85)*x^4 + (-94)*x^5 + (-129)*x^6 + (-85)*x^7 + (-101)*x^8 + (-69)*x^9 + (-32)*x^10 + (-21)*x^11 + (-2)*x^12)*p

def reduced : (ZMod 47)[X] := (23) + (19)*X^1 + (11)*X^2 + (41)*X^3 + (30)*X^4 + (10)*X^5 + (34)*X^6 + (1)*X^7

theorem irreducible47 : Irreducible reduced := by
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
  have : CharP (AdjoinRoot g) 47 := charP_of_injective_algebraMap' (ZMod 47) 47
  refine exclude x ?_ g.natDegree hg.natDegree_pos
    ((natDegree_le_of_dvd u mq.ne_zero).trans h.2) (sub_eq_zero.mp r)
  simpa only [reduced,map_add,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ev

#print axioms irreducible47
end
end SepticProof
