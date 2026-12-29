import OddSigns
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {A B R D E : ℚ[X]} {q r : Code}
theorem signEq {K : Type} [Field K] {a b x : K} (h : a^2 = x^2) (l : b^2 = x^2)
    (s : a = x ↔ b = x) : a = b := by
  by_cases e : a = x
  · exact e.trans (s.mp e).symm
  exact ((sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left e).trans
    ((sq_eq_sq_iff_eq_or_eq_neg.mp l).resolve_left (mt s.mpr e)).symm

abbrev Tags (A : ℚ[X]) := Bool × (A.rootSet ACQ → Bool)
def tag (A B D : ℚ[X]) : Tags A :=
  (decide (A.natDegree < 7 ∧ D.coeff 7 = B.coeff 7),fun z => decide (aeval z.val D = aeval z.val B))

theorem tagUnique (f : Frame A B R) (s : solves A B R D q) (t : solves A B R E r)
    (h : tag A B D = tag A B E) : q = r := by
  apply f.sameCode s t
  · intro z hz
    let x : A.rootSet ACQ := ⟨z,(mem_rootSet_of_ne f.nz).mpr hz⟩
    have a := congrFun (congrArg Prod.snd h) x
    have v {U : ℚ[X]} {y : Code} (u : solves A B R U y) :
        aeval z U ^ 2 = aeval z B ^ 2 := by
      rw [← map_pow,u.2,map_add,map_mul,hz,zero_mul,add_zero,map_pow]
    apply signEq (v s) (v t)
    simpa [tag,x] using a
  intro l
  apply signEq (f.infinity s l) (f.infinity t l)
  simpa [tag,l] using congrArg Prod.fst h

theorem codeBound (f : Frame A B R) :
    ∃ T : Finset Code, T.card ≤ 128 ∧ ∀ q D, solves A B R D q → q ∈ T := by
  let S := {q : Code // ∃ D, solves A B R D q}
  let F : S → Tags A := fun x => tag A B x.property.choose
  have inj : Function.Injective F := by
    intro x y h
    exact Subtype.ext (tagUnique f x.property.choose_spec y.property.choose_spec h)
  have : Finite S := Finite.of_injective F inj
  let := Fintype.ofFinite S
  refine ⟨(univ : Finset S).image Subtype.val,?_,fun q D e =>
    mem_image.mpr ⟨⟨q,D,e⟩,mem_univ _,rfl⟩⟩
  apply card_image_le.trans
  rw [card_univ]
  have h : Fintype.card (A.rootSet ACQ) ≤ A.natDegree := by
    rw [Set.fintypeCard_eq_ncard]
    exact ncard_rootSet_le A ACQ
  by_cases d : A.natDegree < 7
  · apply (Fintype.card_le_of_injective F inj).trans
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Fintype.card (A.rootSet ACQ) ≤ 6 by omega))).trans (by decide)
  have i : Function.Injective (fun x => (F x).2) := by
    intro x y l
    exact inj (Prod.ext (by simp [F,tag,d]) l)
  apply (Fintype.card_le_of_injective _ i).trans
  rw [Fintype.card_fun,Fintype.card_bool]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (h.trans ((le_max_left _ _).trans f.top.le))).trans (by decide)
#print axioms codeBound
end
end TraceSeven.Contact
