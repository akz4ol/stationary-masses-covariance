import QuadStep
namespace NormCount
variable {m g a b c d t x r : ℤ}

def Period (m g a b c d x r : ℤ) :=
  g ∣ r ∧ stepFor m g a b x r ∧ stepFor m g c d x r

theorem periodExists (hm : m ≠ 0) (hg : g ≠ 0) (a b c d x : ℤ) :
    ∃ r : ℤ, r ≠ 0 ∧ Period m g a b c d x r ∧ ∀ i, Period m g a b c d x i → r ∣ i := by
  apply generator
  · rintro u v ⟨i,⟨j,k⟩,l,o⟩ ⟨p,⟨q,w⟩,s,z⟩
    exact ⟨dvd_sub i p,⟨by rw [mul_sub]; exact dvd_sub j q,
      by rw [sub_mul]; exact dvd_sub k w⟩,
      by rw [mul_sub]; exact dvd_sub l s,by rw [sub_mul]; exact dvd_sub o z⟩
  · rintro u v ⟨i,⟨j,k⟩,l,o⟩
    exact ⟨dvd_mul_of_dvd_left i _,⟨by rw [← mul_assoc]; exact dvd_mul_of_dvd_left j _,
      by rw [mul_right_comm]; exact dvd_mul_of_dvd_left k _⟩,
      by rw [← mul_assoc]; exact dvd_mul_of_dvd_left l _,
      by rw [mul_right_comm]; exact dvd_mul_of_dvd_left o _⟩
  · have e := dvd_mul_right m g
    exact ⟨m*g,⟨dvd_mul_left _ _,⟨dvd_mul_of_dvd_right e _,dvd_mul_of_dvd_left e _⟩,
      dvd_mul_of_dvd_right e _,dvd_mul_of_dvd_left e _⟩,mul_ne_zero hm hg⟩

theorem gain (hr : g ∣ r) (h : stepFor m g a b x r) :
    ∃ A B : ℤ, m*A = a*r^2 ∧ m*B = r*(2*a*x+b) := by
  obtain ⟨k,hk⟩ := hr
  have v : m ∣ a*r^2 := by
    have e : a*r^2 = g*a*r*k := by rw [hk]; ring
    rw [e]
    exact dvd_mul_of_dvd_left h.1 _
  obtain ⟨A,e⟩ := v
  obtain ⟨B,w⟩ := h.2
  exact ⟨A,B,e.symm,w.symm⟩

theorem common {y : ℤ} (e : part m t x = part m t y)
    (ax : m ∣ (x-t)*(a*(x+t)+b)) (ay : m ∣ (y-t)*(a*(y+t)+b))
    (cx : m ∣ (x-t)*(c*(x+t)+d)) (cy : m ∣ (y-t)*(c*(y+t)+d)) :
    Period m (part m t x) a b c d x (y-x) := by
  have u : (part m t x : ℤ) ∣ x-t := Int.gcd_dvd_right _ _
  have v : (part m t x : ℤ) ∣ y-t := by rw [e]; exact Int.gcd_dvd_right _ _
  exact ⟨by simpa using dvd_sub v u,validStep ax ay e,validStep cx cy e⟩
end NormCount
