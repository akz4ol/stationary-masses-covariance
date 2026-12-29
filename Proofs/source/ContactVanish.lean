import ContactMask
open Polynomial Finset
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] {A B R D : ℚ[X]} {q : Code}

theorem nullTest (a b r x : Vec K) (h t u v w : K)
    (e : ∀ i, x i^2 = b i^2 + a i*(u*a i+v*b i+w*r i)) :
    obstruction a b r (fun i => h*(x i-t*a i)) h = 0 := by
  apply obstructionZero _ _ _ _ _ (h^2*(u-t^2)) (h^2*v) (h^2*w) (-2*h*t)
  intro i
  linear_combination h^2 * e i

theorem Frame.vanish (u : Frame A B R) (s : solves A B R D q)
    (d : A.natDegree = 7) (f : ℚ →+* K) {z : Seven → K}
    (h : ∀ i, (A.map f).eval (z i) = 0) :
    witness (A.map f) (B.map f) (R.map f) z = 0 := by
  rw [witness]
  by_cases n : denom z = 0
  · rw [n,zero_mul,zero_mul]
  obtain ⟨e,he,t⟩ := u.signs s d f n h
  obtain ⟨l,hl⟩ := Sectional.eliminate d (u.bound s)
  have m (x : K) : interp z (fun i => (B.map f).eval (z i)) e x =
      denom z * ((D.map f).eval x - f l * (A.map f).eval x) := by
    have r := reproduce n (fun i => (B.map f).eval (z i)) e ((D-C l*A).map f)
      (natDegree_map_le.trans hl) (by
        intro i
        simp only [Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,h,
          mul_zero,sub_zero,t]) x
    simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,eval_sub,
      eval_mul,eval_C] using r
  apply mul_eq_zero_of_right
  apply prod_eq_zero he
  simp only [atom,m]
  apply nullTest _ _ _ (fun i => (D.map f).eval (sites K i)) _ _ (f q.u) (f q.v) (f q.w)
  intro i
  have eq := congrArg (fun p : ℚ[X] => (p.map f).eval (sites K i)) s.2
  simpa only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    eval_pow,eval_add,eval_mul,eval_C] using eq
#print axioms Frame.vanish
end
end TraceSeven.Contact
