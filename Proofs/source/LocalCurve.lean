import Planar
open Polynomial
namespace HeightDet
noncomputable section

def rat (P : Bi[X]) := P.map rationalize
def fiber (P : Bi[X]) (x y : ℤ) := P.map (atPair x y)

structure Admissible (P : Bi[X]) (d : ℕ) : Prop where
  irreducible : Irreducible ((rat P).map keyMap)
  high : 7 ≤ (rat P).natDegree
  size : ∀ i, LineBound ((rat P).coeff i) d

theorem localCurve {S : Type} [Fintype S] {p H E d : ℕ} {P : Bi[X]}
    (ok : Admissible P d) (a l z : S → ℤ) (r t s b : ℤ)
    (root : ∀ i, (fiber P (a i) (l i)).eval (z i) = 0)
    (x0 : ∀ i, (p:ℤ) ∣ a i - r) (y0 : ∀ i, (p:ℤ) ∣ l i - t)
    (start : ∀ i, z i ≡ s [ZMOD p])
    (inv : ∀ i, (b : ZMod p) *
      (((fiber P (a i) (l i)).derivative.eval (z i) : ℤ) : ZMod p) = 1)
    (hp : 1 < p) (h : H^7 ≤ p^18)
    (large : Nat.factorial (Fintype.card (Rows (cutoff E))) ≤ H)
    (bounds : ∀ i, |a i| ≤ H ∧ |l i| ≤ H ∧ |z i| ≤ (H:ℤ)^E) :
    ∃ G : Q2, G ≠ 0 ∧ LineBound G (((rat P).natDegree+6)*max d (cutoff E)) ∧
      ∀ i, ratPair (a i) (l i) G = 0 := by
  choose x hx using x0
  choose y hy using y0
  have xa (i) : (p:ℤ)*x i + r = a i := (sub_eq_iff_eq_add.mp (hx i)).symm
  have yl (i) : (p:ℤ)*y i + t = l i := (sub_eq_iff_eq_add.mp (hy i)).symm
  have e (i) : (P.map (translate r t)).map (atPair (p*x i) (p*y i)) = fiber P (a i) (l i) := by
    rw [Polynomial.map_map,shifted,xa,yl]; rfl
  obtain ⟨c,nc,hc⟩ := localRelation (p := p) (E := E) (P.map (translate r t)) x y z r t s b
    (fun i => by rw [e]; exact root i) start (fun i => by rw [e]; exact inv i) hp h large
    (fun i => by rw [xa,yl]; exact bounds i)
  refine ⟨cut (rat P) c,nontrivialCut ok.irreducible ok.high nc,cutBound ok.size c,?_⟩
  intro i
  apply cutEval (z := z i) ok.high
  · rw [rat,Polynomial.map_map,ratXY,← Polynomial.map_map]
    change eval ((Int.castRingHom ℚ) (z i)) ((fiber P (a i) (l i)).map _) = _
    rw [eval_map_apply,root,map_zero]
  · simpa only [xa,yl] using hc i
end
end HeightDet
