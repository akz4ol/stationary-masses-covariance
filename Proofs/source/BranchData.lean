import PencilData
import Five
open Polynomial Module
namespace SevenPencil
noncomputable section
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] (D : Data K)
local notation "S" => PowerSeries K
abbrev t {K : Type} [Field K] : PowerSeries K := PowerSeries.X
abbrev cc : S →+* K := PowerSeries.constantCoeff
abbrev c : K →+* S := PowerSeries.C
abbrev ι : K[X] →+* S := Polynomial.coeToPowerSeries.ringHom
def W := (raw D).map ι
def U := (W D) * C (c D.G.leadingCoeff⁻¹)
theorem formula : (W D) = D.B.map c * C t + X^2 * D.G.map c := by
  have h : ι.comp C = (c (K := K)) := by apply RingHom.ext; intro a; exact Polynomial.coe_C a
  have e : ι X = (t (K := K)) := Polynomial.coe_X
  rw [W,raw,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,e,Polynomial.map_map,h,
    Polynomial.map_map,h,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]

theorem mon : (U D).Monic := by
  have hg : D.G ≠ 0 := by intro h; have := D.gd; simp [h] at this
  have le : (D.B.map c * C t).natDegree ≤ 6 :=
    natDegree_mul_le.trans (by rw [natDegree_map,natDegree_C]; simpa using D.bd)
  have nd : (X^2 * D.G.map c).natDegree = 7 := by
    rw [natDegree_mul (by simp) (Polynomial.map_ne_zero hg),natDegree_X_pow,natDegree_map,D.gd]
  rw [Monic,U,leadingCoeff_mul,leadingCoeff_C,(formula D),leadingCoeff_add_of_degree_lt
    (degree_lt_degree (by omega : (D.B.map c * C t).natDegree < (X^2 * D.G.map c).natDegree)),
    leadingCoeff_mul,leadingCoeff_X_pow,one_mul,leadingCoeff_map,← map_mul,
    mul_inv_cancel₀ (lc D),map_one]

theorem red : (U D).map cc = X^2 * D.G * C D.G.leadingCoeff⁻¹ := by
  have h : cc.comp c = RingHom.id K := by ext; simp [cc,c]
  have e : cc (t (K := K)) = 0 := PowerSeries.constantCoeff_X
  rw [U,(formula D),Polynomial.map_mul,Polynomial.map_C,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_C,e,map_zero,mul_zero,zero_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_map,h,Polynomial.map_id]
  simp [cc,c]

theorem lifts (x : D.G.rootSet K) : ∃ y : S, (W D).eval y = 0 ∧ cc y = x.val := by
  have he : D.G.eval x.val = 0 := by simpa using (mem_rootSet.mp x.property).2
  have nx : x.val ≠ 0 := by intro h; rw [h] at he; exact D.g0 he
  have dx : (derivative D.G).eval x.val ≠ 0 := by
    simpa using D.simple.aeval_derivative_ne_zero ((mem_rootSet.mp x.property).2)
  have vr : cc ((U D).eval (c x.val)) = 0 := by
    rw [← eval_map_apply,(red D),show cc (c x.val) = x.val from PowerSeries.constantCoeff_C _]
    simp [he]
  have dr : cc ((derivative (U D)).eval (c x.val)) ≠ 0 := by
    rw [← eval_map_apply,← derivative_map,(red D),show cc (c x.val) = x.val from PowerSeries.constantCoeff_C _]
    simp [derivative_mul,he,nx,dx,lc D]
  let I := Ideal.span ({t} : Set S)
  have a : (U D).eval (c x.val) ∈ I := Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr vr)
  have b := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr dr)
  obtain ⟨y,hy,l⟩ := HenselianRing.is_henselian (U D) (mon D) (c x.val) a (b.map (Ideal.Quotient.mk I))
  have v := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp l)
  rw [map_sub,PowerSeries.constantCoeff_C,sub_eq_zero] at v
  rw [IsRoot.def,U,eval_mul,eval_C] at hy
  exact ⟨y,(mul_eq_zero.mp hy).resolve_right
    ((map_ne_zero_iff c (c (K := K)).injective).mpr (inv_ne_zero (lc D))),v⟩

local notation "L" => FractionRing S
abbrev incl := algebraMap S L
theorem noSplit : ¬ ((W D).map incl).Splits := by
  intro sp
  have su : (U D).Splits := by
    apply Splits.of_splits_map_of_injective (IsFractionRing.injective S L)
    · rw [U,Polynomial.map_mul,Polynomial.map_C]
      exact sp.mul (.C _)
    · intro a ha
      apply (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed S)
      refine ⟨(U D),(mon D),?_⟩
      rw [← eval_map]
      exact (mem_roots ((mon D).map _).ne_zero).mp ha
  have hz : (0:K) ∈ ((U D).map cc).roots := by
    rw [mem_roots ((mon D).map _).ne_zero,IsRoot.def,(red D)]
    simp
  rw [su.roots_map_of_ne_zero ((mon D).map _).ne_zero] at hz
  obtain ⟨y,hy,hz⟩ := Multiset.mem_map.mp hz
  have hy' := (mem_roots (mon D).ne_zero).mp hy
  rw [IsRoot.def,U,eval_mul,eval_C] at hy'
  have e := (mul_eq_zero.mp hy').resolve_right
    ((map_ne_zero_iff c (c (K := K)).injective).mpr (inv_ne_zero (lc D)))
  obtain ⟨z,rfl⟩ := PowerSeries.X_dvd_iff.mpr hz
  rw [(formula D),eval_add,eval_mul,eval_C,eval_mul,eval_pow,eval_X] at e
  have m : (D.B.map c).eval (t*z) + t*(z^2*(D.G.map c).eval (t*z)) = 0 := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := K))
    rw [mul_zero]
    change t * _ = 0
    linear_combination e
  have r := congrArg cc m
  rw [map_add,map_mul,show cc (t (K := K)) = 0 from PowerSeries.constantCoeff_X,zero_mul,add_zero,
    ← eval_map_apply,Polynomial.map_map,show cc.comp c = RingHom.id K by ext; simp [cc,c],
    Polynomial.map_id,map_mul,show cc (t (K := K)) = 0 from PowerSeries.constantCoeff_X,zero_mul,map_zero] at r
  exact D.b0 r


variable [CharZero K] [IsAlgClosed K]
theorem lineDegree : 5040 ≤ finrank (T K) (p D).SplittingField := by
  classical
  have inj : Function.Injective (incl.comp (ι (K := K))) :=
    (IsFractionRing.injective S L).comp (Polynomial.coe_injective K)
  let f : T K →+* L := IsFractionRing.lift inj
  let _ := f.toAlgebra
  have comm : (algebraMap (T K) L).comp emb = incl.comp ι := by
    apply RingHom.ext
    intro x
    exact IsFractionRing.lift_algebraMap (K := T K) inj x
  have eq : (p D).map (algebraMap (T K) L) = (W D).map incl := by
    rw [p,W,Polynomial.map_map,comm,Polynomial.map_map]
  have count : Fintype.card (D.G.rootSet K) = 5 :=
    (card_rootSet_eq_natDegree D.simple (IsAlgClosed.splits _)).trans D.gd
  choose y hy he using (lifts D)
  have h : Function.Injective (fun i => incl (y i)) := by
    intro i j e
    have k := IsFractionRing.injective S L e
    exact Subtype.ext (by rw [← he i,← he j,k])
  refine Geometric.five («L» := L) (p D) (pirr D) (pd D) (by rw [eq]; exact (noSplit D)) count _ h ?_
  intro i
  rw [aeval_def,← eval_map,eq,eval_map_apply,hy,map_zero]

theorem lineS7 : Nonempty ((p D).Gal ≃* Equiv.Perm (Fin 7)) :=
  (GenericSeven.maximal (p D) (pd D).le (lineDegree D)).1
end
end SevenPencil
