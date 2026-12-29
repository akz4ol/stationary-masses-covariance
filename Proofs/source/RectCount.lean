import RectAssoc
import RectSlope
import Rescale
open Polynomial Finset
namespace HeightDet
noncomputable section
set_option maxHeartbeats 1800000

def startCurve (d : ℕ) := max (Nat.factorial 72) (Nat.factorial (slots d))
def rectangleCost (d : ℕ) := Kcurve d (slopeCost d)

theorem rectCount {n d : ℕ} {F : Q2} (h : Component F d) (high : 3 ≤ F.natDegree)
    (hn : startCurve d ≤ n) (S : Finset (ℤ × ℤ))
    (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11 ∧ ratPair u.1 u.2 F = 0) :
    S.card ≤ rectangleCost d * n^4 := by
  obtain ⟨l,t⟩ := max_le_iff.mp hn
  obtain ⟨w,nw,c,r⟩ := fit h t S pts
  let P := boxPoly w
  let G := rationalize P
  have gx : (exchange G).natDegree ≤ (exchange F).natDegree := boxX w
  have gy : G.natDegree ≤ F.natDegree := boxY w
  have nz : G ≠ 0 := boxNe nw
  have ev (u) (hu : u ∈ S) : (line P u.1).eval u.2 = 0 := by
    rw [line,eval_map]
    exact r u hu
  by_cases dv : F ∣ G
  · have a := sameComponent h nz gx gy dv
    have q := high.trans (natDegree_le_of_dvd dv nz)
    have ok : LargeCurve P d := ⟨a.irred (by omega),q,a.bounds.size⟩
    apply le_trans _ (Nat.mul_le_mul_right _ (uniformCost ((boxDeg w).trans h.bounds.snd) (slopeCost d)))
    apply curveCount ok l
    · exact fun u hu => ⟨ev u hu,(pts u hu).1,(pts u hu).2.1⟩
    · exact fun u _ => intVertical a (show G.natDegree ≠ 0 by omega) u.1
    intro u hu
    exact boxSlope h.bounds.fst h.bounds.snd ((Nat.self_le_factorial _).trans t) c
      (pts u hu).1 (pts u hu).2.1
  have ax : Axes G d := ⟨gx.trans h.bounds.fst,gy.trans h.bounds.snd⟩
  apply (crossBound h (by omega) ax dv S (fun u hu =>
    ⟨(pts u hu).2.2,(lineEval P _ _).trans (by rw [ev u hu,Int.cast_zero])⟩)).trans
  have p : 1 ≤ n^4 := Nat.one_le_pow _ _ ((Nat.factorial_pos _).trans_le l)
  apply le_trans _ (Nat.mul_le_mul_left (rectangleCost d) p)
  rw [mul_one]
  exact Nat.le_add_left _ _
#print axioms rectCount
end
end HeightDet
