import TransitiveTrace
open Polynomial Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [CharZero F] {p Q : F[X]} {k : ℕ}

theorem simpleFactorDegree (h : Irreducible p) (d : p.natDegree = 7)
    (kpos : 0 < k) (iq : Irreducible Q) (dv : Q ∣ normalized k p)
    (simple : ¬Q ∣ (normalized k p).derivative) :
    7 ≤ Q.natDegree*k := by
  obtain ⟨e⟩ := enumExists d h.separable
  let f := algebraMap F p.SplittingField
  have l : (normalized k p).map f = ∏ t ∈ subsets k, (X-C (value (label e) t)) := by
    rw [normalized,eqMap,splitEq k _ (labelProd d e)]
  have sp : ((normalized k p).map f).Splits := by
    rw [l]
    exact Splits.prod fun _ _ => Splits.X_sub_C _
  have nz : normalized k p ≠ 0 := (monicEq k _).ne_zero
  have qsp : (Q.map f).Splits := sp.of_dvd (Polynomial.map_ne_zero nz)
    (map_dvd (Polynomial.mapRingHom f) dv)
  obtain ⟨x,hx⟩ := qsp.exists_eval_eq_zero (degree_ne_of_natDegree_ne
    (by rw [natDegree_map]; exact iq.natDegree_pos.ne'))
  have r : aeval x Q = 0 := by rw [aeval_def,← eval_map]; exact hx
  have v : aeval x (normalized k p).derivative ≠ 0 := by
    have co : IsCoprime Q (normalized k p).derivative :=
      of_not_not (fun z => simple (iq.dvd_iff_not_isCoprime.mpr z))
    obtain ⟨a,b,ab⟩ := co
    intro z
    have w := congrArg (aeval x) ab
    simp [r,z] at w
  have z : ((normalized k p).map f).eval x = 0 := by
    obtain ⟨a,b⟩ := dv
    rw [b,Polynomial.map_mul,eval_mul,hx,zero_mul]
  rw [l,eval_prod,prod_eq_zero_iff] at z
  obtain ⟨s,hs,a⟩ := z
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at a
  subst x
  exact traceDeg h d e kpos iq.ne_zero hs r v

theorem obstruction (d : p.natDegree = 7) (kpos : 0 < k) (ks : k ≤ 3)
    (iq : Irreducible Q) (lo : Q.natDegree ≤ 2) (dv : Q ∣ normalized k p)
    (simple : ¬Q ∣ (normalized k p).derivative) : ¬Irreducible p := by
  intro h
  have bad := (simpleFactorDegree h d kpos iq dv simple).trans (Nat.mul_le_mul lo ks)
  exact (by decide : ¬7 ≤ 2*3) bad
#print axioms obstruction
end
end TraceSeven
