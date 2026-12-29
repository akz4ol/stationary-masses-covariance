import Chart
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Topology.Algebra.Polynomial
import PhyLean.RootIsolation
/-! A rational cut checker for algebraic roots. Signed isolators can be
normalized independently. GCD and coprime-cofactor proofs are used for ties. -/
namespace PhyLean.Cut
open Set

structure Data where
  l : ℚ
  r : ℚ
  eval : ℚ → ℚ

/-- On the bracket, eval is negative to the left and positive to the right. -/
structure Signed (a : Data) (x : ℝ) (p : ℝ → ℝ) : Prop where
  left : a.l < x
  right : x < a.r
  continuous : Continuous p
  exact_eval : ∀ t : ℚ, p t = a.eval t
  zero : p x = 0
  neg : ∀ t : ℝ, a.l ≤ t → t < x → p t < 0
  pos : ∀ t : ℝ, x < t → t ≤ a.r → 0 < p t

variable {a b : Data} {p q : ℝ → ℝ} {x y : ℝ}
theorem signed_of_unique (l : a.l < x) (r : x < a.r) (c : Continuous p)
    (ev : ∀ t : ℚ, p t = a.eval t) (z : p x = 0)
    (unique : ∀ t ∈ Icc (a.l : ℝ) a.r, p t = 0 → t = x)
    (lo : p a.l < 0) (hi : 0 < p a.r) : Signed a x p := by
  refine ⟨l,r,c,ev,z,?_,?_⟩
  · intro t u v
    by_contra! w
    obtain ⟨s,⟨h,k⟩,e⟩ := intermediate_value_Icc u c.continuousOn (show (0:ℝ) ∈ Icc (p a.l) (p t) from ⟨lo.le,w⟩)
    exact (k.trans_lt v).ne (unique s ⟨h,k.trans (v.le.trans r.le)⟩ e)
  intro t u v
  by_contra! w
  obtain ⟨s,⟨h,k⟩,e⟩ := intermediate_value_Icc v c.continuousOn (show (0:ℝ) ∈ Icc (p t) (p a.r) from ⟨w,hi.le⟩)
  exact (u.trans_le h).ne' (unique s ⟨l.le.trans (u.le.trans h),k⟩ e)

theorem Signed.only (A : Signed a x p) {t : ℝ} (l : a.l ≤ t) (r : t ≤ a.r)
    (e : p t = 0) : t = x := by
  rcases lt_trichotomy t x with h|h|h
  · exact ((A.neg t l h).ne e).elim
  · exact h
  exact ((A.pos t h r).ne' e).elim

def below (a : Data) (t : ℚ) : Prop := a.r ≤ t ∨ (a.l < t ∧ 0 < a.eval t)
def above (a : Data) (t : ℚ) : Prop := t ≤ a.l ∨ (t < a.r ∧ a.eval t < 0)
instance (a : Data) (t : ℚ) : Decidable (below a t) := by unfold below; infer_instance
instance (a : Data) (t : ℚ) : Decidable (above a t) := by unfold above; infer_instance

theorem Signed.below_iff (A : Signed a x p) (t : ℚ) : below a t ↔ x < t := by
  have e : 0 < a.eval t ↔ 0 < p t := by rw [A.exact_eval]; norm_cast
  unfold below
  rw [e,← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)]
  constructor
  · rintro (h|⟨h,u⟩)
    · exact A.right.trans_le h
    rcases lt_trichotomy (t:ℝ) x with l|l|l
    · exact (u.not_ge (A.neg t h.le l).le).elim
    · rw [l,A.zero] at u; exact (lt_irrefl _ u).elim
    exact l
  intro h
  rcases le_total (a.r:ℝ) t with l|l
  · exact Or.inl l
  exact Or.inr ⟨A.left.trans h,A.pos t h l⟩

theorem Signed.above_iff (A : Signed a x p) (t : ℚ) : above a t ↔ (t:ℝ) < x := by
  have e : a.eval t < 0 ↔ p t < 0 := by rw [A.exact_eval]; norm_cast
  unfold above
  rw [e,← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)]
  constructor
  · rintro (h|⟨h,u⟩)
    · exact h.trans_lt A.left
    rcases lt_trichotomy (t:ℝ) x with l|l|l
    · exact l
    · rw [l,A.zero] at u; exact (lt_irrefl _ u).elim
    exact (u.not_ge (A.pos t l h.le).le).elim
  intro h
  rcases le_total (t:ℝ) a.l with l|l
  · exact Or.inl l
  exact Or.inr ⟨h.trans A.right,A.neg t l h⟩

/-- Polynomial identity certificates. The cofactor condition follows, for
example, from a Bézout identity for the two cofactors. -/
structure Factor (p q : ℝ → ℝ) (g : ℚ → ℚ) where
  G : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  cg : Continuous G
  cu : Continuous u
  cv : Continuous v
  eval : ∀ t : ℚ, G t = g t
  first : ∀ t, p t = G t*u t
  second : ∀ t, q t = G t*v t
  coprime : ∀ t, u t = 0 → v t ≠ 0

def tie (a b : Data) (g : ℚ → ℚ) : Prop :=
  max a.l b.l < min a.r b.r ∧ g (max a.l b.l)*g (min a.r b.r) < 0
instance (a b : Data) (g : ℚ → ℚ) : Decidable (tie a b g) := by unfold tie; infer_instance

variable {g : ℚ → ℚ}
private theorem cross {f : ℝ → ℝ} {l r : ℝ} (c : Continuous f) (h : l < r)
    (e : f l*f r < 0) : ∃ t ∈ Ioo l r, f t = 0 := by
  rcases mul_neg_iff.mp e with ⟨a,b⟩|⟨a,b⟩
  · exact intermediate_value_Ioo' h.le c.continuousOn ⟨b,a⟩
  exact intermediate_value_Ioo h.le c.continuousOn ⟨a,b⟩

theorem tie_iff (A : Signed a x p) (B : Signed b y q) (F : Factor p q g) :
    tie a b g ↔ x = y := by
  let l := max a.l b.l
  let r := min a.r b.r
  have la : (a.l:ℝ) ≤ l := by exact_mod_cast (le_max_left a.l b.l)
  have lb : (b.l:ℝ) ≤ l := by exact_mod_cast (le_max_right a.l b.l)
  have ra : (r:ℝ) ≤ a.r := by exact_mod_cast (min_le_left a.r b.r)
  have rb : (r:ℝ) ≤ b.r := by exact_mod_cast (min_le_right a.r b.r)
  have e : tie a b g ↔ (l:ℝ) < r ∧ F.G l*F.G r < 0 := by
    rw [F.eval,F.eval]; unfold tie l r; norm_cast
  rw [e]
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨t,⟨m,n⟩,z⟩ := cross F.cg h k
    exact (A.only (la.trans m.le) (n.le.trans ra) (by rw [F.first,z,zero_mul])).symm.trans
      (B.only (lb.trans m.le) (n.le.trans rb) (by rw [F.second,z,zero_mul]))
  rintro rfl
  have h : (l:ℝ) < x := by unfold l; rw [Rat.cast_max]; exact max_lt A.left B.left
  have k : x < (r:ℝ) := by unfold r; rw [Rat.cast_min]; exact lt_min A.right B.right
  refine ⟨h.trans k,?_⟩
  by_contra! bad
  have u := mul_neg_of_neg_of_pos (A.neg l la h) (A.pos r k ra)
  have v := mul_neg_of_neg_of_pos (B.neg l lb h) (B.pos r k rb)
  rw [F.first,F.first,mul_mul_mul_comm] at u
  rw [F.second,F.second,mul_mul_mul_comm] at v
  obtain ⟨s,⟨i,j⟩,z⟩ := cross F.cu (h.trans k)
    (lt_of_not_ge fun t => u.not_ge (mul_nonneg bad t))
  obtain ⟨t,⟨i',j'⟩,z'⟩ := cross F.cv (h.trans k)
    (lt_of_not_ge fun t => v.not_ge (mul_nonneg bad t))
  have es := A.only (la.trans i.le) (j.le.trans ra) (by rw [F.first,z,mul_zero])
  have et := B.only (lb.trans i'.le) (j'.le.trans rb) (by rw [F.second,z',mul_zero])
  rw [es] at z
  rw [et] at z'
  exact F.coprime x z z'

def check (a b : Data) (g : ℚ → ℚ) (t : ℚ) : Option Ordering :=
  if tie a b g then some .eq else
  if below a t ∧ above b t then some .lt else
  if above a t ∧ below b t then some .gt else none

theorem correct (A : Signed a x p) (B : Signed b y q) (F : Factor p q g) (t : ℚ) :
    check a b g t =
      if x = y then some .eq else
      if x < t ∧ (t:ℝ) < y then some .lt else
      if (t:ℝ) < x ∧ y < t then some .gt else none := by
  simp only [check,tie_iff A B F,A.below_iff,A.above_iff,B.below_iff,B.above_iff]

theorem complete (A : Signed a x p) (B : Signed b y q) (F : Factor p q g) :
    ∃ t : ℚ, check a b g t = some (compare x y) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨t,i,j⟩ := exists_rat_btwn h
    exact ⟨t,by simp [correct A B F,h.ne,i,j,compare_lt_iff_lt.mpr h]⟩
  · subst y; exact ⟨0,by simp [correct A B F]⟩
  obtain ⟨t,i,j⟩ := exists_rat_btwn h
  exact ⟨t,by simp [correct A B F,h.ne',i,j,j.not_gt,compare_gt_iff_gt.mpr h]⟩
end PhyLean.Cut
namespace PhyLean.Cut
open Polynomial
noncomputable section

def realEval (p : ℚ[X]) (x : ℝ) : ℝ := aeval x p

theorem rational_eval (p : ℚ[X]) (x : ℚ) : realEval p x = ((p.eval x : ℚ) : ℝ) := by
  simpa [realEval] using
    (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) x p)

local instance : GCDMonoid ℚ[X] := EuclideanDomain.gcdMonoid _

def gcdFactor (p q : ℚ[X]) (h : q ≠ 0) :
    Factor (realEval p) (realEval q) (fun t => (GCDMonoid.gcd p q).eval t) where
  G := realEval (GCDMonoid.gcd p q)
  u := realEval (p / GCDMonoid.gcd p q)
  v := realEval (q / GCDMonoid.gcd p q)
  cg := Polynomial.continuous_aeval _
  cu := Polynomial.continuous_aeval _
  cv := Polynomial.continuous_aeval _
  eval := rational_eval _
  first := by
    intro x
    unfold realEval
    rw [← map_mul,EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right h) (gcd_dvd_left _ _)]
  second := by
    intro x
    unfold realEval
    rw [← map_mul,EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right h) (gcd_dvd_right _ _)]
  coprime := by
    intro t a b
    obtain ⟨i,j,e⟩ := isCoprime_div_gcd_div_gcd (p := p) h
    have r := congrArg (aeval t : ℚ[X] →ₐ[ℚ] ℝ) e
    unfold realEval at a b
    rw [map_add,map_mul,map_mul,a,b,mul_zero,mul_zero,map_one,zero_add] at r
    exact zero_ne_one r

theorem certified_comparison {a b : Data} {x y : ℝ} {p q : ℚ[X]}
    (A : Signed a x (realEval p)) (B : Signed b y (realEval q)) :
    ∃ t : ℚ, check a b (fun r => (GCDMonoid.gcd p q).eval r) t = some (compare x y) := by
  have h : q ≠ 0 := by
    intro e
    have k := B.neg b.l le_rfl B.left
    simp [realEval,e] at k
  exact complete A B (gcdFactor p q h)

#print axioms certified_comparison
end
end PhyLean.Cut
namespace PhyLean.Reversible.InteriorExample
open Polynomial
noncomputable section
set_option maxHeartbeats 3000000
def rationalP : ℚ[X] := (1257034048630839759164782643526709181761589582075249303118083694622147815) + (-27511997414135015869767530233945957889601054675266234720699458502283180)*X^1 + (-286509249309618027949678546949322568816100085584777605169006483809044204)*X^2 + (4957328581457357644725590161424575438111018481034776882459919184220940264)*X^3 + (1850166352495993147594076183320582905558568012500636168426005748522927030)*X^4 + (-962263290485140535698135859245687106073663371054084315138565220865748572)*X^5 + (4826062278240107741533163108606905214359035312686747274321308372455017352)*X^6 + (3679232860046905305667120751567143237118689870325007463981423385606119600)*X^7
theorem evaluation (x : ℝ) : aeval x rationalP = valueP x := by
  norm_num [rationalP,valueP,map_ofNat]

theorem algebraic : IsAlgebraic ℚ chain.negativePart := by
  refine ⟨rationalP,?_,(evaluation _).trans polynomial_optimum⟩
  intro e
  have h := evaluation 0
  rw [e,map_zero] at h
  norm_num [valueP] at h

private def W (t : ℝ) := ((-1330833689992224497586664111883383765769688461943327120536145245423348651547017439819/2500000000000000000)) + ((1801391877169111449431508194027875156653181370088878225379068133715291184746940178213/2500000000000000))*t^1 + ((1423504416702739584656797828470452706363950441013741032171352961156426825043386130921/2500000000000))*t^2 + ((12069257323640942414780144466363735253912850852973922802135915896897970362011221173/500000000))*t^3 + ((27166371808539477496510409664118931148770158853859995279550798955769740002299347/500000))*t^4 + ((124397505219923245436555663699524783022322483271076473577781163800181875928399/2500))*t^5 + ((107089528562372339018952046061607637480042897661707654831290923185367168774/5))*t^6 + (3679232860046905305667120751567143237118689870325007463981423385606119600)*t^7
private theorem shift (z : ℝ) : valueP z = -W (-1019/1000-z) := by
  unfold W valueP
  ring

theorem increasing {x y : ℝ} (h : x < y) (hy : y ≤ -1019/1000) : valueP x < valueP y := by
  rw [shift,shift,neg_lt_neg_iff]
  have l : 0 ≤ -1019/1000-y := sub_nonneg.mpr hy
  have m : -1019/1000-y < -1019/1000-x := by linarith
  unfold W
  gcongr

def lower : ℝ := -101952020989912175733/100000000000000000000
def upper : ℝ := -101952020989912175732/100000000000000000000

theorem enclosure : lower < chain.negativePart ∧ chain.negativePart < upper := by
  have a : valueP lower < 0 := by norm_num [lower,valueP]
  have b : 0 < valueP upper := by norm_num [upper,valueP]
  have k : lower ≤ -1019/1000 := by norm_num [lower]
  constructor
  · rcases lt_trichotomy lower chain.negativePart with e|e|e
    · exact e
    · rw [e,polynomial_optimum] at a; exact (lt_irrefl _ a).elim
    have t := increasing e k
    rw [polynomial_optimum] at t
    exact (t.not_ge a.le).elim
  rcases lt_trichotomy chain.negativePart upper with e|e|e
  · exact e
  · rw [← e,polynomial_optimum] at b; exact (lt_irrefl _ b).elim
  have t := increasing e improved_trial.le
  rw [polynomial_optimum] at t
  exact (t.not_ge b.le).elim

theorem exact_value {z : ℝ} (h : z ≤ -1019/1000) :
    valueP z = 0 ↔ z = chain.negativePart := by
  constructor
  · intro e
    rcases lt_trichotomy z chain.negativePart with a|a|a
    · exact ((increasing a improved_trial.le).ne (e.trans polynomial_optimum.symm)).elim
    · exact a
    exact ((increasing a h).ne (polynomial_optimum.trans e.symm)).elim
  rintro rfl
  exact polynomial_optimum

theorem isolation : Isolates valueP lower upper := by
  refine ⟨chain.negativePart,⟨enclosure,polynomial_optimum⟩,?_⟩
  rintro z ⟨m,e⟩
  exact (exact_value (m.2.le.trans (by norm_num [upper]))).mp e

theorem sharp_root {z : ℝ} (m : z ∈ Set.Ioo lower upper) (e : valueP z = 0) :
    IsGreatest {c | chain.Valid c} z ∧
      ∃ f, chain.critical z f ∧ ∃ t : ℝ, t ≠ 0 ∧
        chain.score f = fun i => t*chain.direction 1 (slope z) i := by
  have eq := (exact_value (m.2.le.trans (by norm_num [upper]))).mp e
  subst z
  obtain ⟨f,hf⟩ := chain.critical_below_floor indefinite interior.1
  exact ⟨(chain.negative_sharp indefinite).2,f,hf,
    (algebraic_critical (chain.negative_sharp indefinite).1.ne hf).2⟩

#print axioms algebraic
#print axioms exact_value
#print axioms isolation
#print axioms sharp_root
end
end PhyLean.Reversible.InteriorExample
