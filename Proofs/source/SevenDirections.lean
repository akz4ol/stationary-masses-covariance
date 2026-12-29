import PhyLean.Septic
import Mathlib.Algebra.Order.Star.Real

/-! Private Phase 2. Three-state rigidity, finite projective reduction and sharpness.
The first part uses weighted centering to reduce the determinant to a mixed
contrast on a plane. Cyclic changes of basis cover all singleton masses.
The second tracks the top coefficient together with the affine chart.
The third constructs an indefinite joint law attaining seven real directions. -/
open Finset Matrix
namespace PhyLean.Reversible
noncomputable section
variable (C : Reversible 3)
set_option maxHeartbeats 2000000

private def k (i j : Fin 3) := C.P i j / C.π j
private theorem ks (i j) : C.k i j = C.k j i := by
  unfold k
  rw [div_eq_div_iff (C.positive j).ne' (C.positive i).ne']
  simpa only [mul_comm] using C.balance i j

private theorem mass : C.π 0+C.π 1+C.π 2 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using C.total

private theorem kr (i) :
    C.k i 0*C.π 0+C.k i 1*C.π 1+C.k i 2*C.π 2 = 1 := by
  simp only [k,div_mul_cancel₀ _ (C.positive _).ne']
  simpa [Fin.sum_univ_succ,add_assoc] using C.stochastic i

private def u (g : Fin 3 → ℝ) (i : Fin 3) :=
  C.k i 0*(g 1^2-g 2^2)+C.k i 1*(g 2^2-g 0^2)+C.k i 2*(g 0^2-g 1^2)

private def b (g : Fin 3 → ℝ) (i : Fin 3) :=
  C.third g*(C.second g-g i^2)+2*C.second g*(C.second g+pairTerms g)*g i

private theorem reduced (g) : C.septic g =
    C.π 0^2*C.π 1^2*C.π 2*(C.u g 1*C.b g 0-C.u g 0*C.b g 1) := by
  have l (i j) : C.H i j = C.π i*(C.k i j*C.π j) := by
    rw [k,div_mul_cancel₀ _ (C.positive j).ne']; rfl
  have m (i) : C.rhs5 g i = C.π i*C.b g i := rfl
  simp only [septic,det3,row5,l,m,u]
  ring

private theorem cross (g) (mg : C.mean g = 0) (z : C.septic g = 0) :
    (C.u g 0-C.u g 2)*(C.b g 1-C.b g 2) =
    (C.u g 1-C.u g 2)*(C.b g 0-C.b g 2) := by
  have us : C.π 0*C.u g 0+C.π 1*C.u g 1+C.π 2*C.u g 2 = 0 := by
    unfold u
    rw [C.ks 1 0,C.ks 2 0,C.ks 2 1]
    have h := C.kr 1
    have j := C.kr 2
    rw [C.ks 1 0] at h
    rw [C.ks 2 0,C.ks 2 1] at j
    linear_combination (g 1^2-g 2^2)*C.kr 0+(g 2^2-g 0^2)*h+(g 0^2-g 1^2)*j
  have bs : C.π 0*C.b g 0+C.π 1*C.b g 1+C.π 2*C.b g 2 = 0 := by
    have h : C.π 0*g 0+C.π 1*g 1+C.π 2*g 2 = 0 := by
      simpa [mean,Fin.sum_univ_succ,add_assoc] using mg
    have t : C.π 0*g 0^2+C.π 1*g 1^2+C.π 2*g 2^2 = C.second g := by
      simp [second,mean,Fin.sum_univ_succ,add_assoc]
    unfold b
    linear_combination C.third g*C.second g*C.mass - C.third g*t +
      2*C.second g*(C.second g+pairTerms g)*h
  rw [C.reduced] at z
  have zz := (mul_eq_zero.mp z).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (C.positive 0).ne')
      (pow_ne_zero _ (C.positive 1).ne')) (C.positive 2).ne')
  apply mul_left_cancel₀ (C.positive 2).ne'
  linear_combination (C.b g 0-C.b g 1)*us + (C.u g 1-C.u g 0)*bs -
    (C.π 0+C.π 1+C.π 2)*zz


private def Probe (p q w A B Z : ℝ) : Prop :=
  ∀ x y z : ℝ, p*x+q*y+w*z = 0 →
    let V := p*x^2+q*y^2+w*z^2
    let J := p*x^3+q*y^3+w*z^3
    let T := x*y+x*z+y*z
    (A*(y^2-z^2)+Z*(z^2-x^2))*((y-z)*(2*V*(V+T)-J*(y+z))) =
    (Z*(y^2-z^2)+B*(z^2-x^2))*((x-z)*(2*V*(V+T)-J*(x+z)))

private theorem ordinary {p q w A B Z : ℝ} (h : Probe p q w A B Z)
    (t : p+q+w=1) (hw : 0<w) (l : w<1) (ne : 2*w ≠ 1) :
    A+B-2*Z=0 := by
  let r := (1-w)/w
  have hr : 0 < r := div_pos (by linarith) hw
  have wr : w*r = 1-w := by unfold r; field_simp
  have hn : 1-r ≠ 0 := by
    intro e
    apply ne
    nlinarith
  have a := h 1 1 (-r) (by linarith)
  dsimp only at a
  rw [show p*1^2+q*1^2+w*(-r)^2=r by
        linear_combination t+(r-1)*wr,
      show p*1^3+q*1^3+w*(-r)^3=r*(1-r) by
        linear_combination t+(-r^2+r-1)*wr] at a
  apply mul_left_cancel₀ (show r*(1-r)^2*(1+r)^3 ≠ 0 by
    exact mul_ne_zero (mul_ne_zero hr.ne' (pow_ne_zero _ hn)) (by positivity))
  linear_combination a

private theorem special {p q w A B Z : ℝ} (h : Probe p q w A B Z)
    (t : p+q+w=1) (hp : 0<p) (hq : 0<q) (e : 2*w=1)
    (a : A=0) (b' : B=0) : A+B-2*Z=0 := by
  subst A B
  let r := 2*p
  have hr : 0 < r := by unfold r; positivity
  have hl : 0 < 1-r := by unfold r; linarith
  have m := h 1 0 (-r) (by unfold r; nlinarith)
  dsimp only at m
  rw [show p*1^2+q*0^2+w*(-r)^2=r*(1+r)/2 by
        unfold r; linear_combination 2*p^2*e,
      show p*1^3+q*0^3+w*(-r)^3=r*(1+r)*(1-r)/2 by
        unfold r; linear_combination -4*p^3*e] at m
  apply mul_left_cancel₀ (show 0 < r^3*(1+r)^2*(1-r) by positivity).ne'
  linear_combination 4*m


private theorem Probe.rotate {p q w A B Z : ℝ} (h : Probe p q w A B Z) :
    Probe q w p (A+B-2*Z) A (A-Z) := by
  intro x y z m
  have a := h z x y (by linarith)
  dsimp only at a ⊢
  rw [show p*z^2+q*x^2+w*y^2=q*x^2+w*y^2+p*z^2 by ring,
    show p*z^3+q*x^3+w*y^3=q*x^3+w*y^3+p*z^3 by ring,
    show z*x+z*y+x*y=x*y+x*z+y*z by ring] at a
  generalize q*x^2+w*y^2+p*z^2 = V, q*x^3+w*y^3+p*z^3 = J,
    x*y+x*z+y*z = T at a ⊢
  linear_combination a

private theorem Probe.all {p q w A B Z : ℝ} (h : Probe p q w A B Z)
    (t : p+q+w=1) (hp : 0<p) (hq : 0<q) (hw : 0<w) : A+B-2*Z=0 := by
  by_cases e : 2*w=1
  · have a := ordinary h.rotate (by linarith) hp (by linarith) (by linarith)
    have b' := ordinary h.rotate.rotate (by linarith) hq (by linarith) (by linarith)
    exact special h t hp hq e (by linarith) (by linarith)
  exact ordinary h t hw (by linarith) e

private theorem rigidity (zero : ∀ g, C.mean g = 0 → C.septic g = 0) :
    ∀ i j, C.H i j = C.π i*C.π j := by
  let A := C.k 0 0 - 2*C.k 0 2 + C.k 2 2
  let B := C.k 1 1 - 2*C.k 1 2 + C.k 2 2
  let Z := C.k 0 1 - C.k 0 2 - C.k 1 2 + C.k 2 2
  have h : Probe (C.π 0) (C.π 1) (C.π 2) A B Z := by
    intro x y z m
    let g : Fin 3 → ℝ := ![x,y,z]
    have mg : C.mean g = 0 := by simpa [g,mean,Fin.sum_univ_succ,add_assoc] using m
    have c := C.cross g mg (zero g mg)
    simp only [u,b,C.ks 1 0,C.ks 2 0,C.ks 2 1] at c
    have v : C.second g = C.π 0*x^2+C.π 1*y^2+C.π 2*z^2 := by
      simp [second,mean,g,Fin.sum_univ_succ,add_assoc]
    have j : C.third g = C.π 0*x^3+C.π 1*y^3+C.π 2*z^3 := by
      simp [third,mean,g,Fin.sum_univ_succ,add_assoc]
    dsimp only
    rw [← v,← j,show x*y+x*z+y*z = pairTerms g from rfl]
    generalize C.second g = V, C.third g = J, pairTerms g = T at c ⊢
    rw [show g 0 = x from rfl,show g 1 = y from rfl,show g 2 = z from rfl] at c
    unfold A B Z
    linear_combination c
  have p := C.positive
  have t := C.mass
  have a := h.all t (p 0) (p 1) (p 2)
  have d := h.rotate.all (by linarith) (p 1) (p 2) (p 0)
  have e := h.rotate.rotate.all (by linarith) (p 2) (p 0) (p 1)
  have l : A=0 := by linarith
  have s : B=0 := by linarith
  have r : Z=0 := by linarith
  unfold A at l
  unfold B at s
  unfold Z at r
  have f := C.kr 0
  have m := C.kr 1
  have n := C.kr 2
  rw [C.ks 1 0] at m
  rw [C.ks 2 0,C.ks 2 1] at n
  have x : C.k 0 2 = C.k 2 2 := by
    linear_combination f-n-C.π 0*l-C.π 1*r-(C.k 0 2-C.k 2 2)*t
  have y : C.k 1 2 = C.k 2 2 := by
    linear_combination m-n-C.π 0*r-C.π 1*s-(C.k 1 2-C.k 2 2)*t
  have z : C.k 2 2 = 1 := by
    linear_combination n-C.π 0*x-C.π 1*y-C.k 2 2*t
  intro i j
  have u' : C.k i j = 1 := by
    fin_cases i <;> fin_cases j <;> simp [C.ks 1 0,C.ks 2 0,C.ks 2 1] <;> linarith
  rw [k,div_eq_iff (p j).ne',one_mul] at u'
  change C.π i*C.P i j = _
  rw [u']

theorem septic_zero_iff :
    (∀ g, C.mean g = 0 → C.septic g = 0) ↔ ∀ i j, C.H i j = C.π i*C.π j := by
  refine ⟨C.rigidity,fun h g _ => ?_⟩
  simp only [septic,det3,row5,h]
  ring

end
end PhyLean.Reversible

namespace PhyLean.Reversible
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000
private def Bin (n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ (∀ s, p.eval s = f 1 s) ∧ p.coeff n = f 0 1

namespace Bin
variable {f g : ℝ → ℝ → ℝ} {m n : ℕ}
private theorem add (a : Bin n f) (b : Bin n g) : Bin n (fun x y => f x y + g x y) := by
  obtain ⟨p,h,i,j⟩ := a
  obtain ⟨q,l,r,s⟩ := b
  exact ⟨p+q,(natDegree_add_le p q).trans (max_le h l),fun t => by rw [eval_add,i,r],
    by rw [coeff_add,j,s]⟩

private theorem sub (a : Bin n f) (b : Bin n g) : Bin n (fun x y => f x y - g x y) := by
  obtain ⟨p,h,i,j⟩ := a
  obtain ⟨q,l,r,s⟩ := b
  exact ⟨p-q,(natDegree_sub_le p q).trans (max_le h l),fun t => by rw [eval_sub,i,r],
    by rw [coeff_sub,j,s]⟩

private theorem mul (a : Bin m f) (b : Bin n g) : Bin (m+n) (fun x y => f x y * g x y) := by
  obtain ⟨p,h,i,j⟩ := a
  obtain ⟨q,l,r,s⟩ := b
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add h l),fun t => by rw [eval_mul,i,r],
    by rw [coeff_mul_add_eq_of_natDegree_le h l,j,s]⟩

private theorem con (c : ℝ) : Bin 0 (fun _ _ => c) :=
  ⟨Polynomial.C c,by simp,by simp,by simp⟩
private theorem fst : Bin 1 (fun x _ => x) := ⟨1,by simp,by simp,by simp [coeff_one]⟩
private theorem snd : Bin 1 (fun _ y => y) := ⟨X,by simp,by simp,by simp⟩
end Bin

variable (C : Reversible 3)
open Bin
theorem septic_polynomial :
    ∃ p : ℝ[X], p.natDegree ≤ 7 ∧ (∀ s, p.eval s = C.septic (C.direction 1 s)) ∧
      p.coeff 7 = C.septic (C.direction 0 1) := by
  change Bin 7 (fun x y => C.septic (C.direction x y))
  have d (i : Fin 3) : Bin 1 (fun x y => C.direction x y i) := by
    fin_cases i
    · exact Bin.fst
    · exact Bin.snd
    change Bin 1 (fun x y => -(C.π 0*x+C.π 1*y)/C.π 2)
    rw [show (fun x y => -(C.π 0*x+C.π 1*y)/C.π 2) = (fun x y => (-1)*(C.π 0*x+C.π 1*y)*(C.π 2)⁻¹) by funext x y; ring]
    exact ((con (-1)).mul (((con _).mul Bin.fst).add ((con _).mul Bin.snd))).mul (con _)
  have sq (i) : Bin 2 (fun x y => C.direction x y i ^ 2) := by
    simp only [sq]; exact (d i).mul (d i)
  have V : Bin 2 (fun x y => C.second (C.direction x y)) := by
    simp [second,mean,Fin.sum_univ_succ]
    exact ((con _).mul (sq 0)).add (((con _).mul (sq 1)).add ((con _).mul (sq 2)))
  have J : Bin 3 (fun x y => C.third (C.direction x y)) := by
    have cube (i) : Bin 3 (fun x y => C.direction x y i ^ 3) := by
      simp only [show (3:ℕ) = 2+1 from rfl, pow_succ _ 2]
      exact (sq i).mul (d i)
    simp [third,mean,Fin.sum_univ_succ]
    exact ((con _).mul (cube 0)).add (((con _).mul (cube 1)).add ((con _).mul (cube 2)))
  have T : Bin 2 (fun x y => pairTerms (C.direction x y)) :=
    (((d 0).mul (d 1)).add ((d 0).mul (d 2))).add ((d 1).mul (d 2))
  have B (i) : Bin 5 (fun x y => C.rhs5 (C.direction x y) i) :=
    (con (C.π i)).mul ((J.mul (V.sub (sq i))).add ((((con 2).mul V).mul (V.add T)).mul (d i)))
  have R (i) : Bin 5 (fun x y => C.row5 (C.direction x y) i) :=
    ((con (C.H 0 i)).mul (B 1)).sub ((con (C.H 1 i)).mul (B 0))
  have E (i j k : Fin 3) := (con (C.π i)).mul
    ((((con (C.π j)).mul (sq j)).mul (R k)).sub (((con (C.π k)).mul (sq k)).mul (R j)))
  exact ((E 0 1 2).add (E 1 2 0)).add (E 2 0 1)
end
end PhyLean.Reversible
namespace PhyLean.Reversible
open Polynomial Finset Matrix
noncomputable section
variable (C : Reversible 3)

theorem chart_zero_iff :
    (∀ s, C.septic (C.direction 1 s) = 0) ↔ ∀ i j, C.H i j = C.π i*C.π j := by
  rw [← C.septic_zero_iff]
  constructor
  · intro h g mg
    obtain ⟨p,_,ev,top⟩ := C.septic_polynomial
    have hp : p = 0 := Polynomial.funext fun s => by rw [ev,h,eval_zero]
    rw [hp,coeff_zero] at top
    have eq : C.π 0*g 0+C.π 1*g 1+C.π 2*g 2 = 0 := by
      simpa [mean,Fin.sum_univ_succ,add_assoc] using mg
    have pos := C.positive 2
    by_cases a : g 0 = 0
    · have e : g = fun i => g 1*C.direction 0 1 i := by
        funext i
        fin_cases i
        · simpa [direction] using a
        · simp [direction]
        change g 2 = g 1*(-(C.π 0*0+C.π 1*1)/C.π 2)
        rw [a] at eq
        field_simp
        linarith
      calc
        _ = C.septic (fun i => g 1*C.direction 0 1 i) := congrArg C.septic e
        _ = 0 := by rw [septic_scale,← top,mul_zero]
    have e : g = fun i => g 0*C.direction 1 (g 1/g 0) i := by
      funext i
      fin_cases i
      · simp [direction]
      · change g 1 = g 0*(g 1/g 0); field_simp
      change g 2 = g 0*(-(C.π 0*1+C.π 1*(g 1/g 0))/C.π 2)
      field_simp
      linarith
    calc
      _ = C.septic (fun i => g 0*C.direction 1 (g 1/g 0) i) := congrArg C.septic e
      _ = 0 := by rw [septic_scale,h,mul_zero]
  intro h s
  apply h
  simp [mean,direction,Fin.sum_univ_succ,mul_div_cancel₀ _ (C.positive 2).ne']

theorem septic_directions (h : ¬ ∀ i j, C.H i j = C.π i*C.π j) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ 7 ∧ ∀ a b : ℝ,
      (a,b) ∈ S ↔ (a = 1 ∨ (a = 0 ∧ b = 1)) ∧ C.septic (C.direction a b) = 0 := by
  classical
  obtain ⟨p,deg,ev,top⟩ := C.septic_polynomial
  have ne : p ≠ 0 := by
    intro e
    exact h (C.chart_zero_iff.mp fun s => by rw [← ev,e,eval_zero])
  let T := p.roots.toFinset.image (fun s => ((1 : ℝ),s))
  have m (a b : ℝ) : (a,b) ∈ T ↔ a = 1 ∧ C.septic (C.direction a b) = 0 := by
    simp [T,Polynomial.mem_roots ne,IsRoot,ev,eq_comm,and_comm]
    rintro rfl; rfl
  have le : T.card ≤ p.natDegree :=
    card_image_le.trans (p.roots.toFinset_card_le.trans (card_roots' p))
  by_cases z : C.septic (C.direction 0 1) = 0
  · have lt : p.natDegree < 7 := lt_of_le_of_ne deg fun e =>
      (leadingCoeff_ne_zero.mpr ne) (by rw [leadingCoeff,e,top,z])
    refine ⟨insert (0,1) T,(card_insert_le _ _).trans (by omega),?_⟩
    intro a b
    rw [mem_insert,m,Prod.mk.injEq]
    by_cases e : a = 0
    · subst a; by_cases l : b = 1 <;> simp [l,z]
    simp [e]
  refine ⟨T,le.trans deg,fun a b => ?_⟩
  rw [m]
  by_cases e : a = 0
  · subst a; by_cases l : b = 1 <;> simp [l,z]
  simp [e]

theorem seven_directions (h : ¬ C.H.PosSemidef) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ 7 ∧
      (∀ d ∈ S, C.septic (C.direction d.1 d.2) = 0) ∧
      ∀ g, C.mean g = 0 → C.second g = 1 → C.septic g = 0 →
        ∃ d ∈ S, ∃ t : ℝ, t ≠ 0 ∧ g = fun i => t*C.direction d.1 d.2 i := by
  have ne : ¬ ∀ i j, C.H i j = C.π i*C.π j := by
    intro e
    apply h
    have j : C.H = vecMulVec C.π (star C.π) := by ext i j; simp [e,vecMulVec]
    rw [j]
    exact posSemidef_vecMulVec_self_star _
  obtain ⟨S,n,m⟩ := C.septic_directions ne
  refine ⟨S,n,fun ⟨a,b⟩ u => ((m a b).mp u).2,?_⟩
  intro g mg sg z
  obtain ⟨a,b,t,r,u,e,v⟩ := C.projective_cover mg sg z
  exact ⟨(a,b),(m a b).mpr ⟨r,v⟩,t,u,e⟩

#print axioms septic_zero_iff
#print axioms septic_polynomial
#print axioms chart_zero_iff
#print axioms septic_directions
#print axioms seven_directions
end
end PhyLean.Reversible

namespace PhyLean.Reversible
theorem seven_formula (C : Reversible 3) (h : ¬ C.H.PosSemidef) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ 7 ∧
      IsLeast (C.tangentRoots ∪ C.faceRoots ∪
        {c | ∃ d ∈ S, ∃ t : ℝ, t ≠ 0 ∧
          ∃ g, g = (fun i => t*C.direction d.1 d.2 i) ∧
            C.mean g = 0 ∧ C.second g = 1 ∧ C.third g ≠ 0 ∧
            (∀ i, g i < C.recoveryMean g) ∧ C.critical c (C.recover g)})
        C.negativePart := by
  obtain ⟨S,n,m,cover⟩ := C.seven_directions h
  have l := C.septic_formula h
  refine ⟨S,n,?_,?_⟩
  · rcases l.1 with a|⟨g,z,e,v,b,p,r⟩
    · exact Or.inl a
    obtain ⟨d,i,t,u,k⟩ := cover g e v z
    exact Or.inr ⟨d,i,t,u,g,k,e,v,b,p,r⟩
  rintro c (a|⟨d,i,t,_,g,k,e,v,b,p,r⟩)
  · exact l.2 (Or.inl a)
  exact l.2 (Or.inr ⟨g,by rw [k,septic_scale,m d i,mul_zero],e,v,b,p,r⟩)
#print axioms seven_formula
end PhyLean.Reversible

open Matrix
namespace PhyLean.Reversible.SevenExample
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Symmetric joint weights [1,9,1;9,20,17;1,17,16] divided by 91. -/
def chain : Reversible 3 where
  π := ![11/91,46/91,34/91]
  P := !![1/11,9/11,1/11;9/46,10/23,17/46;1/34,1/2,8/17]
  positive := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]
  nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  stochastic := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]
  balance := by intro i j; fin_cases i <;> fin_cases j <;> norm_num

theorem indefinite : ¬ chain.H.PosSemidef := by
  intro h
  have r := h.dotProduct_mulVec_nonneg ![(3:ℝ),-1,0]
  norm_num [star_trivial,dotProduct,mulVec,H,chain,Fin.sum_univ_succ] at r

private def Q (s : ℝ) := 7571027475 + 12568425364*s - 160999532892*s^2 -
  446740044564*s^3 + 285278805768*s^4 + 1987363717680*s^5 +
  2102074478880*s^6 + 680610406400*s^7

private theorem chart (s : ℝ) :
    chain.septic (chain.direction 1 s) = (529/189716031198865444)*Q s := by
  simp only [Q,septic,det3,row5,rhs5,second,third,mean,pairTerms,H,chain,direction,
    Fin.sum_univ_succ,Function.comp_apply,of_apply,cons_val_zero,cons_val_one,cons_val_two,
    cons_val_succ,cons_val_fin_one,vecHead,vecTail]
  ring

private theorem crossing (x y : ℝ) (h : x < y) (l : Q x * Q y < 0) :
    ∃ s ∈ Set.Ioo x y, chain.septic (chain.direction 1 s) = 0 := by
  have c : Continuous Q := by unfold Q; fun_prop
  have t : ∃ s ∈ Set.Ioo x y, Q s = 0 := by
    rcases mul_neg_iff.mp l with ⟨a,b⟩|⟨a,b⟩
    · exact intermediate_value_Ioo' h.le c.continuousOn ⟨b,a⟩
    · exact intermediate_value_Ioo h.le c.continuousOn ⟨a,b⟩
  obtain ⟨s,m,e⟩ := t
  exact ⟨s,m,by rw [chart,e,mul_zero]⟩

theorem seven_distinct :
    ∃ a b c d e f g : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧
      ∀ s ∈ ({a,b,c,d,e,f,g} : Finset ℝ), chain.septic (chain.direction 1 s) = 0 := by
  obtain ⟨a,⟨al,ar⟩,az⟩ := crossing (-3/2) (-1) (by norm_num) (by norm_num [Q])
  obtain ⟨b,⟨bl,br⟩,bz⟩ := crossing (-1) (-2/3) (by norm_num) (by norm_num [Q])
  obtain ⟨c,⟨cl,cr⟩,cz⟩ := crossing (-2/3) (-1/2) (by norm_num) (by norm_num [Q])
  obtain ⟨d,⟨dl,dr⟩,dz⟩ := crossing (-1/2) (-1/3) (by norm_num) (by norm_num [Q])
  obtain ⟨e,⟨el,er⟩,ez⟩ := crossing (-1/3) 0 (by norm_num) (by norm_num [Q])
  obtain ⟨f,⟨fl,fr⟩,fz⟩ := crossing 0 (1/3) (by norm_num) (by norm_num [Q])
  obtain ⟨g,⟨gl,gr⟩,gz⟩ := crossing (1/3) (1/2) (by norm_num) (by norm_num [Q])
  refine ⟨a,b,c,d,e,f,g,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

#print axioms indefinite
#print axioms seven_distinct
end
end PhyLean.Reversible.SevenExample

namespace PhyLean.Reversible.SevenExample
open Finset
/-- Seven is sharp for the projective determinant test before feasibility filtering. -/
theorem sharp :
    ∃ S : Finset (ℝ × ℝ), S.card = 7 ∧ ∀ a b : ℝ,
      (a,b) ∈ S ↔ (a = 1 ∨ (a = 0 ∧ b = 1)) ∧ chain.septic (chain.direction a b) = 0 := by
  classical
  have ne : ¬ ∀ i j, chain.H i j = chain.π i*chain.π j := by
    intro h
    have e := h 0 0
    norm_num [H,chain] at e
  obtain ⟨S,n,m⟩ := chain.septic_directions ne
  obtain ⟨a,b,c,d,e,f,g,ab,bc,cd,de,ef,fg,z⟩ := seven_distinct
  let T : Finset ℝ := {a,b,c,d,e,f,g}
  have card : T.card = 7 := by
    have ha : a ∉ ({b,c,d,e,f,g} : Finset ℝ) := by
      simp only [mem_insert,mem_singleton,not_or]
      repeat' apply And.intro
      all_goals linarith
    have hb : b ∉ ({c,d,e,f,g} : Finset ℝ) := by
      simp only [mem_insert,mem_singleton,not_or]
      repeat' apply And.intro
      all_goals linarith
    have hc : c ∉ ({d,e,f,g} : Finset ℝ) := by
      simp only [mem_insert,mem_singleton,not_or]
      repeat' apply And.intro
      all_goals linarith
    have hd : d ∉ ({e,f,g} : Finset ℝ) := by
      simp only [mem_insert,mem_singleton,not_or]
      repeat' apply And.intro
      all_goals linarith
    have he : e ∉ ({f,g} : Finset ℝ) := by
      simp only [mem_insert,mem_singleton,not_or]
      repeat' apply And.intro
      all_goals linarith
    have hf : f ∉ ({g} : Finset ℝ) := by
      simp only [mem_singleton]
      linarith
    unfold T
    rw [card_insert_of_notMem ha,
      card_insert_of_notMem hb,
      card_insert_of_notMem hc,
      card_insert_of_notMem hd,
      card_insert_of_notMem he,
      card_insert_of_notMem hf,card_singleton]
  have sub : T.image (fun x => ((1:ℝ),x)) ⊆ S := by
    intro x hx
    obtain ⟨s,i,rfl⟩ := mem_image.mp hx
    exact (m 1 s).mpr ⟨Or.inl rfl,z s i⟩
  have lower := card_le_card sub
  rw [card_image_of_injective _ (by intro x y e; exact (Prod.mk.inj e).2),card] at lower
  exact ⟨S,le_antisymm n lower,m⟩
#print axioms sharp
end PhyLean.Reversible.SevenExample

namespace PhyLean.Reversible.SevenExample
theorem positive_joint (i j : Fin 3) : 0 < chain.H i j := by
  fin_cases i <;> fin_cases j <;> norm_num [H,chain]
#print axioms positive_joint
end PhyLean.Reversible.SevenExample
