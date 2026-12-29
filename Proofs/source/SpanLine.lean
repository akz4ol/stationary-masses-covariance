import Adapt
import BuildLine
open Polynomial
namespace Sectional
noncomputable section
variable {K L : Type} [Field K] [Field L] {p q r f g : K[X]}

theorem spanAdd (a : span3 p q r f) (b : span3 p q r g) : span3 p q r (f+g) := by
  obtain ⟨x,y,z,rfl⟩ := a
  obtain ⟨u,v,w,rfl⟩ := b
  refine ⟨x+u,y+v,z+w,?_⟩
  simp only [map_add]; ring

theorem spanMul (s : K) (a : span3 p q r f) : span3 p q r (C s*f) := by
  obtain ⟨x,y,z,rfl⟩ := a
  refine ⟨s*x,s*y,s*z,?_⟩
  simp only [map_mul]; ring

theorem spanSub (a : span3 p q r f)
    {u v w : K[X]} (hu : span3 u v w p) (hv : span3 u v w q) (hw : span3 u v w r) :
    span3 u v w f := by
  obtain ⟨x,y,z,rfl⟩ := a
  exact spanAdd (spanAdd (spanMul x hu) (spanMul y hv)) (spanMul z hw)

theorem spanMap (i : K →+* L) (s : L) (a : span3 p q r f) :
    span3 (taylor s (p.map i)) (taylor s (q.map i)) (taylor s (r.map i))
      (taylor s (f.map i)) := by
  obtain ⟨x,y,z,rfl⟩ := a
  refine ⟨i x,i y,i z,?_⟩
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_add,taylor_mul,taylor_C]

variable [Algebra (T K) L] [Algebra K L] [IsScalarTower K (T K) L]

theorem shiftTerm (a p : K[X]) :
    taylor (algebraMap (T K) L RatFunc.X) ((term a p).map (algebraMap (T K) L)) =
      C (atT L a) * shift L p := by
  have e : (algebraMap (T K) L).comp (algebraMap K (T K)) = algebraMap K L :=
    (IsScalarTower.algebraMap_eq K (T K) L).symm
  rw [term,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,e,taylor_mul,taylor_C]
  rfl

theorem shiftedSpan (p q r : K[X]) :
    span3 (shift L p) (shift L q) (shift L r)
      (taylor (algebraMap (T K) L RatFunc.X) ((tangent p q r).map (algebraMap (T K) L))) := by
  refine ⟨atT L (wr q r),atT L (wr r p),atT L (wr p q),?_⟩
  simp only [tangent,Polynomial.map_add,map_add,shiftTerm]
end
end Sectional
