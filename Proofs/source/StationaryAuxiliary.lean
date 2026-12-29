import Mathlib.LinearAlgebra.Dual.Lemmas
import SurfaceDet
open Matrix Finset
namespace HeightDet
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]

theorem auxiliary (v : S → I → ℤ)
    (sing : ∀ f : I → S, (Matrix.of (fun i j => v (f j) i)).det = 0) :
    ∃ c : I → ℚ, c ≠ 0 ∧ ∀ s, ∑ i, c i * (v s i : ℚ) = 0 := by
  classical
  let u (s : S) (i : I) : ℚ := v s i
  let D := (detRowAlternating : (I → ℚ) [⋀^I]→ₗ[ℚ] ℚ)
  let e (i : I) := (1 : Matrix I I ℚ) i
  have ds (f : I → S) : D (fun i => u (f i)) = 0 := by
    have t := congrArg (Int.castRingHom ℚ) (sing f)
    rw [RingHom.map_det,map_zero,← det_transpose] at t
    exact t
  have lt : Submodule.span ℚ (Set.range u) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have all (i : I) : e i ∈ Submodule.span ℚ (Set.range u) := by rw [h]; trivial
    choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (all i)
    have dn : D.toMultilinearMap e ≠ 0 := (det_one (R := ℚ) (n := I)).trans_ne one_ne_zero
    apply dn
    rw [show e = fun i => ∑ s, a i s • u s from (funext ha).symm,
      MultilinearMap.map_sum _ (fun i s => a i s • u s)]
    apply sum_eq_zero
    intro f _
    change D (fun i => a i (f i) • u (f i)) = 0
    rw [D.map_smul_univ _ (fun i => u (f i)),ds,smul_zero]
  obtain ⟨φ,nφ,hφ⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  have decomp (x : I → ℚ) : ∑ i, φ (e i) * x i = φ x := by
    have h : (∑ i, x i • e i) = x := by
      funext j
      simp [Finset.sum_apply,e,Matrix.one_apply]
    conv_rhs => rw [← h,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨fun i => φ (e i),?_,fun s => (decomp (u s)).trans
    (LinearMap.mem_ker.mp (hφ (Submodule.subset_span (Set.mem_range_self s))))⟩
  intro h
  apply nφ
  apply LinearMap.ext
  intro x
  rw [← decomp]
  exact sum_eq_zero (fun i _ => by rw [show φ (e i) = 0 from congrFun h i,zero_mul])

open Polynomial
theorem commonEquation {p : ℕ} (m : ℕ) (P : Bi[X]) (x y z : S → ℤ) (s b : ℤ)
    (root : ∀ i, (P.map (atPair (p*x i) (p*y i))).eval (z i) = 0)
    (start : ∀ i, z i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((P.map (atPair (p*x i) (p*y i))).derivative.eval (z i) : ℤ) : ZMod p) = 1)
    (Q : I → Bi[X]) (v : S → I → ℤ)
    (ev : ∀ i j, v j i = ((Q i).map (atPair (p*x j) (p*y j))).eval (z j))
    (X : I → ℤ) (hx : ∀ i j, |v j i| ≤ X i)
    (small : (Nat.factorial (Fintype.card I) : ℤ) * (∏ i, X i) <
      (p:ℤ) ^ exponent (Fintype.card I) m) :
    ∃ c : I → ℚ, c ≠ 0 ∧ ∀ j, ∑ i, c i * (v j i : ℚ) = 0 := by
  apply auxiliary
  intro f
  exact surfaceDet (p := p) m P (x ∘ f) (y ∘ f) (z ∘ f) s b
    (fun i => root (f i)) (fun i => start (f i)) (fun i => inv (f i))
    Q _ (fun i j => ev i (f j)) X (fun i j => hx i (f j)) small
end HeightDet
