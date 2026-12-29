import LinePlane
import PathDrop
open Polynomial HeightDet HeightDet.LiftWeight NormCount Finset
namespace TraceSeven
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {i : Idx} {H n k M : ℕ} {u : Triple} {m : Model k}
def paraHit (i : Idx) (v : Pair) :=
  ∃ (w : Arc) (j : ℤ), w.regular ∧ w.atZ j = v ∧
    (septic i w).natDegree = 7 ∧ ¬Irreducible (septic i w)
def remaining (H : ℕ) (i : Idx) (v : Pair) :=
  (original i v).coeff 7 = 0 ∨ planeHit i v H ∨ paraHit i v

theorem triage {S : Finset Triple} {C : Finset Patch} {r : Patch}
    (hi : i ∈ slices H) (large : 2^18 ≤ H)
    (a : SurfaceData k H m.E m.A m.D m.g i S n C) (hr : r ∈ C)
    (ex : exceptionalPath m i S r n M u) :
    remaining H i u.1 := by
  obtain ⟨w,b,e,t,s,f,o,_⟩ := ex
  obtain ⟨z,j,_,v,_⟩ := mem_filter.mp o
  have p := (a.cuts _ hr).1
  by_cases d : (septic i (expandArc r w)).natDegree = 7
  swap
  · exact Or.inl (by rw [← v]; exact drops d _)
  right
  rcases s with ⟨_,_,_,x,y,q,g,l,_⟩|⟨_,_,_,reg,_⟩
  · have bound : (n:ℤ)^7 ≤ H := by exact_mod_cast nSmall large a.scale.2
    obtain ⟨x₁,x₂,y₁,y₂⟩ := a.ready.1 _ (mem_filter.mp z).1
    exact Or.inl (lineHit hi p x y q (g.le.trans bound) (l.le.trans bound)
      (by rwa [abs_of_nonneg x₁]) (by rwa [abs_of_nonneg y₁]) d f v)
  right
  refine ⟨_,j,?_,v,d,f.resolve_left (not_not.mpr d)⟩
  have nz : (r.1:ℤ) ≠ 0 := by exact_mod_cast p.ne_zero
  unfold Arc.regular
  simp only [expandArc]
  convert mul_ne_zero (pow_ne_zero 2 nz) (show w.a*w.d-w.b*w.c ≠ 0 from reg) using 1
  ring

theorem DenseSlice.projected {x : ℕ} (w : DenseSlice m H i x) (hi : i ∈ slices H)
    (large : 2^18 ≤ H) (pos : 0 < k) (ks : k ≤ 3) :
    ∃ V : Finset Pair, V.card = x ∧ ∀ v ∈ V,
      (0 ≤ v.1 ∧ v.1 ≤ H ∧ 0 ≤ v.2 ∧ v.2 ≤ H) ∧ remaining H i v := by
  obtain ⟨S,n,C,M,T,t,sub,a,_,_,_,g⟩ := w.support hi pos ks
  refine ⟨T.image Prod.fst,(card_image_iff.mpr
    (a.ready.2.1.mono (show (↑T : Set Triple) ⊆ ↑S from sub))).trans t,?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨r,hr,e⟩ := g u hu
  exact ⟨a.ready.1 _ (sub hu),triage hi large a hr e⟩
#print axioms DenseSlice.projected
end
end TraceSeven
