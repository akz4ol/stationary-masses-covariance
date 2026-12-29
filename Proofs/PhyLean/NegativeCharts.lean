import PhyLean.NegativeThree

/-! Two projective charts, with both orientations. -/
open Finset
namespace PhyLean.Reversible
noncomputable section
variable (C : Reversible 3)

def direction (a b : ℝ) : Fin 3 → ℝ :=
  ![a,b,-(C.π 0*a+C.π 1*b)/C.π 2]

def unitScore (a b : ℝ) (i : Fin 3) :=
  C.direction a b i / Real.sqrt (C.second (C.direction a b))

theorem cover_scores {g : Fin 3 → ℝ} (mg : C.mean g = 0) (sg : C.second g = 1) :
    ∃ a b, (a = 1 ∨ a = -1 ∨ b = 1 ∨ b = -1) ∧ C.unitScore a b = g := by
  have eq : C.π 0*g 0 + C.π 1*g 1 + C.π 2*g 2 = 0 := by
    simpa [mean,Fin.sum_univ_succ,add_assoc] using mg
  have nz : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
    by_contra! h
    have z : g 2 = 0 := (mul_eq_zero.mp (show C.π 2*g 2 = 0 by
      rw [h.1,h.2] at eq; linarith)).resolve_left (C.positive 2).ne'
    have k : g = 0 := by ext i; fin_cases i <;> simp [h.1,h.2,z]
    simp [k,second,mean] at sg
  obtain ⟨s,hs,u⟩ : ∃ s : ℝ, 0 < s ∧ (g 0 = s ∨ g 0 = -s ∨ g 1 = s ∨ g 1 = -s) := by
    rcases nz with z|z
    · rcases z.lt_or_gt with l|l
      · exact ⟨-g 0,by linarith,.inr (.inl (by ring))⟩
      exact ⟨g 0,l,.inl rfl⟩
    rcases z.lt_or_gt with l|l
    · exact ⟨-g 1,by linarith,.inr (.inr (.inr (by ring)))⟩
    exact ⟨g 1,l,.inr (.inr (.inl rfl))⟩
  refine ⟨g 0/s,g 1/s,?_,?_⟩
  · simp only [div_eq_iff hs.ne',one_mul,neg_one_mul]; exact u
  have d : C.direction (g 0/s) (g 1/s) = fun i => g i/s := by
    funext i
    fin_cases i
    · rfl
    · rfl
    change -(C.π 0*(g 0/s)+C.π 1*(g 1/s))/C.π 2 = g 2/s
    have hp := C.positive 2
    field_simp
    linarith
  have t : C.second (fun i => g i/s) = (1/s)^2 := by
    simp only [second,mean,div_pow,← mul_div_assoc,← Finset.sum_div,one_pow]
    exact congrArg (fun v => v/s^2) sg
  funext i
  rw [unitScore,d,t,Real.sqrt_sq (one_div_pos.mpr hs).le]
  field_simp

def slopeValues : Set ℝ := {c | ∃ a b,
  (a = 1 ∨ a = -1 ∨ b = 1 ∨ b = -1) ∧
  let g := C.unitScore a b
  C.third g ≠ 0 ∧ (∀ i, g i < C.recoveryMean g) ∧
  C.critical c (C.recover g)}

theorem slope_formula (h : ¬ C.H.PosSemidef) :
    IsLeast (C.tangentRoots ∪ C.faceRoots ∪ C.slopeValues) C.negativePart := by
  constructor
  · rcases (C.three_formula h).1 with u|⟨g,mg,sg,p⟩
    · exact Or.inl u
    obtain ⟨a,b,q,rfl⟩ := C.cover_scores mg sg
    exact Or.inr ⟨a,b,q,p⟩
  · rintro c (e|⟨a,b,_,_,_,v⟩)
    · exact (C.root_formula h).2 (Or.inl e)
    exact (C.root_formula h).2 (Or.inr ⟨_,v⟩)

end
end PhyLean.Reversible
