import SpanLine
open Polynomial
namespace Sectional
noncomputable section
variable {K L : Type} [Field K] [Field L]

theorem pencilSpan (D : SevenPencil.Data L) {p q r : L[X]}
    (hb : span3 p q r D.B) (hg : span3 p q r (X^2 * D.G)) :
    let i : L →+* SevenPencil.T L := SevenPencil.emb.comp C
    span3 (p.map i) (q.map i) (r.map i) (SevenPencil.p D) := by
  let i : L →+* SevenPencil.T L := SevenPencil.emb.comp C
  have m {f : L[X]} (hf : span3 p q r f) :
      span3 (p.map i) (q.map i) (r.map i) (f.map i) := by
    simpa only [taylor_zero] using spanMap i 0 hf
  rw [SevenPencil.p,SevenPencil.raw,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_map,Polynomial.map_map,mul_comm]
  exact spanAdd (spanMul _ (m hb)) (m hg)

variable [CharZero K] (L : Type) [Field L] [IsAlgClosed L] [Algebra (T K) L] [Algebra K L]
  [IsScalarTower K (T K) L] [Algebra.IsAlgebraic (T K) L]

theorem existsPencil {u v w p q r : K[X]} (h : Adapted p q r)
    (a : span3 u v w p) (b : span3 u v w q) (c : span3 u v w r) :
    ∃ (D : SevenPencil.Data L) (i : K →+* SevenPencil.T L) (s : SevenPencil.T L),
      span3 (taylor s (u.map i)) (taylor s (v.map i)) (taylor s (w.map i)) (SevenPencil.p D) := by
  obtain ⟨D,t,e,d⟩ := buildLine L h.top h.left h.right h.nq h.nr h.cop h.free
  have hb : span3 (shift L p) (shift L q) (shift L r) D.B :=
    ⟨0,1,t,by rw [e,map_zero,map_one,zero_mul,one_mul,zero_add]⟩
  have hg : span3 (shift L p) (shift L q) (shift L r) (X^2 * D.G) := by
    rw [d]; exact shiftedSpan _ _ _
  let z := algebraMap (T K) L RatFunc.X
  let f := algebraMap K L
  let j : L →+* SevenPencil.T L := SevenPencil.emb.comp C
  refine ⟨D,j.comp f,j z,?_⟩
  have m := pencilSpan D (spanSub hb (spanMap f z a) (spanMap f z b) (spanMap f z c))
    (spanSub hg (spanMap f z a) (spanMap f z b) (spanMap f z c))
  dsimp only at m
  simp only [map_taylor,Polynomial.map_map] at m
  exact m
end
end Sectional
