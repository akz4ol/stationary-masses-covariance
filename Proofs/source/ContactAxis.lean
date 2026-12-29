import ContactTags
open Polynomial NormCount FixedMass
namespace TraceSeven.Contact
noncomputable section
set_option maxHeartbeats 1800000
abbrev Axis := Option ℚ
def left (t : Axis) (x y : ℚ) := match t with
  | none => y
  | some _ => x
def right (t : Axis) (x y : ℚ) := match t with
  | none => x
  | some k => y-k*x
def lead (p q : ℚ[X]) (t : Axis) := match t with
  | none => q
  | some k => p+C k*q
def side (p q : ℚ[X]) (t : Axis) := match t with
  | none => p
  | some _ => q

def row (i : Idx) (x y z : ℚ) := P (alpha i) (beta i) (gamma i) x y z
def U (i : Idx) := row i 1 0 0
def V (i : Idx) := row i 0 1 0
def W (i : Idx) := row i 0 0 1
def Xc (i : Idx) (x : ℤ) := (x:ℚ)/(i.1:ℚ)-alpha i*beta i
def Yc (i : Idx) (y : ℤ) := (y:ℚ)/(i.1:ℚ)-alpha i*gamma i
def Zc (i : Idx) := i.2.2.2/(i.1:ℚ)-beta i*gamma i
def speed (i : Idx) (x : ℤ) := (x:ℚ)*(i.1:ℚ)⁻¹
variable {i : Idx}
theorem rowAxis (h : valid i) (t : Axis) (x y z : ℚ) :
    row i x y z = C (left t x y)*lead (U i) (V i) t+
      C (right t x y)*side (U i) (V i) t+C z*W i := by
  unfold U V W row
  rw [linearNet (show Mass (alpha i) (beta i) (gamma i) from h.1) x y z]
  cases t <;> simp only [lead,side,left,right,map_sub,map_mul] <;> ring

theorem velAxis (h : valid i) (t : Axis) (x y : ℤ) :
    vel i x y = C (left t (speed i x) (speed i y))*lead (U i) (V i) t+
      C (right t (speed i x) (speed i y))*side (U i) (V i) t := by
  simpa only [vel,row,speed,map_zero,zero_mul,add_zero] using rowAxis h t (speed i x) (speed i y) 0

theorem axisExists {a b c d : ℚ} (h : a*d-b*c ≠ 0) :
    ∃ t : Axis, left t a c ≠ 0 ∧ right t a c = 0 ∧ right t b d ≠ 0 := by
  by_cases z : a = 0
  · rw [z,zero_mul,zero_sub,neg_ne_zero,mul_ne_zero_iff] at h
    exact ⟨none,h.2,z,h.1⟩
  refine ⟨some (c/a),z,sub_eq_zero.mpr (div_mul_cancel₀ _ z).symm,?_⟩
  intro g
  change d-c/a*b = 0 at g
  field_simp at g
  exact h (by linear_combination g)
#print axioms axisExists
end
end TraceSeven.Contact
