import ConicHeight
open HeightDet Finset
namespace NormCount
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ}
def straight (q : Co) (r s : ℤ) : Form :=
  ⟨q 3,q 4,q 5,r,s,0,0,0⟩

theorem smallStraight {q : Co} (h : ∀ i, size n 133 (q i)) (hn : 2 ≤ n)
    {r s : ℤ} (a : |r| ≤ 1) (b : |s| ≤ 1) : bounded (straight q r s) n := by
  have z : size n 300 0 := by unfold size; rw [abs_zero]; positivity
  exact ⟨(h 3).up hn (by decide),(h 4).up hn (by decide),(h 5).up hn (by decide),
    (show size n 0 r by simpa [size] using a).up hn (by decide),
    (show size n 0 s by simpa [size] using b).up hn (by decide),z,z,z⟩

theorem normalForm {S : Finset Pair} (sn : S.Nonempty) (hn : 720 ≤ n)
    {F : Q2} (h : quad F) (nz : F ≠ 0)
    (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11 ∧ ratPair u.1 u.2 F = 0) :
    ∃ f : Form, f.det ≠ 0 ∧ bounded f n ∧ ∀ p ∈ S, f.on p := by
  obtain ⟨q,t,b,w⟩ := fitSix hn h nz S pts
  rcases chooseSlope q with ⟨s,l,a⟩|⟨a,e,c⟩
  · exact ⟨_,completeDet a,smallForm b l hn,fun p hp => completeOn s (w p hp)⟩
  have eq (p) (hp : p ∈ S) : q 3*p.1 + q 4*p.2 + q 5 = 0 := by
    simpa [eqn,a,e,c] using w p hp
  have g (r s : ℤ) (p) (hp : p ∈ S) : (straight q r s).on p := by
    simp [Form.on,Form.t,straight,eq p hp]
  by_cases x : q 3 = 0
  · have y : q 4 ≠ 0 := by
      intro z
      obtain ⟨p,hp⟩ := sn
      have v := eq p hp
      simp [x,z] at v
      apply t
      funext i
      fin_cases i <;> simp_all
    exact ⟨straight q 1 0,by simp [Form.det,straight,y],
      smallStraight b (by omega) (by simp) (by simp),g _ _⟩
  exact ⟨straight q 0 1,by simp [Form.det,straight,x],
    smallStraight b (by omega) (by simp) (by simp),g _ _⟩

theorem exceptionalShape {S : Finset Pair} (hn : 720 ≤ n) (large : cost 620 ≤ n)
    {F : Q2} (h : quad F) (nz : F ≠ 0)
    (pts : ∀ u ∈ S, |u.1| ≤ (n:ℤ)^11 ∧ |u.2| ≤ (n:ℤ)^11 ∧ ratPair u.1 u.2 F = 0)
    (many : 3*n^4 < S.card) :
    ∃ f : Form, f.det ≠ 0 ∧ bounded f n ∧ f.special ∧ ∀ p ∈ S, f.on p := by
  obtain ⟨f,a,b,w⟩ := normalForm (card_pos.mp (Nat.zero_le _ |>.trans_lt many)) hn h nz pts
  refine ⟨f,a,b,?_,w⟩
  by_contra r
  have v := curveBound b (by omega) a r S (fun p hp => ⟨(pts p hp).1,(pts p hp).2.1,w p hp⟩)
  have t : n*n ≤ n^4 := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact many.not_ge ((v.trans (Nat.mul_le_mul_right _ large)).trans
    (t.trans (Nat.le_mul_of_pos_left _ (by decide))))
#print axioms exceptionalShape
end
end NormCount
