import Coulomb.OctetFace

noncomputable section
namespace Coulomb.Octet

def profile (v : ℝ) := spectrumOf count (potential v)
def defect (v : ℝ) := 2*profile v 4 - profile v 3 - profile v 5

theorem minimize (v : ℝ) (k : ℤ) (hl : 0 ≤ k) (hu : k ≤ 7) :
    ∃ S, count S = k ∧ profile v k = value v S ∧
      ∀ T, count T = k → value v S ≤ value v T := by
  rw [profile,potential_eq]
  exact sector_value count (value v) k (realizes _ hl hu)

theorem compare (v : ℝ) {k : ℤ} {S : Config} (h : count S = k) :
    profile v k ≤ value v S := by
  rw [profile,potential_eq]
  obtain ⟨_,_,eq,low⟩ := sector_value count (value v) k ⟨S,h⟩
  rw [eq]
  exact low _ h

theorem support {v : ℝ} (h : lo ≤ v ∧ v ≤ hi) (S : Config) :
    0 ≤ loss v S := by
  by_cases a : S = left
  · rw [a,loss_eq]
    linarith
  by_cases b : S = right
  · rw [b,loss,right_value,reference.2.1]
    push_cast
    linarith
  have ht : 0 ≤ tent v := le_min (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
  exact ht.trans (uniform_gap h a b)

theorem two_values {v : ℝ} (h : lo ≤ v ∧ v ≤ hi) :
    profile v 3 = energy left - v ∧ profile v 5 = energy right := by
  obtain ⟨S,c,e,_⟩ := minimize v 3 (by decide) (by decide)
  obtain ⟨T,d,f,_⟩ := minimize v 5 (by decide) (by decide)
  have a := support h S
  have b := support h T
  have x := compare v reference.1
  have y := compare v reference.2.1
  rw [left_value] at x
  rw [right_value] at y
  rw [loss,c] at a
  rw [loss,d] at b
  push_cast at a b
  exact ⟨le_antisymm x (by linarith only [a,e]),le_antisymm y (by linarith only [b,f])⟩

theorem defect_formula {v : ℝ} (h : lo ≤ v ∧ v ≤ hi) : defect v = tent v := by
  obtain ⟨a,b⟩ := two_values h
  obtain ⟨S,c,e,_⟩ := minimize v 4 (by decide) (by decide)
  have l : S ≠ left := by intro hl; rw [hl,reference.1] at c; contradiction
  have r : S ≠ right := by intro hr; rw [hr,reference.2.1] at c; contradiction
  have lo' := uniform_gap h l r
  obtain ⟨T,d,u⟩ := exact_competitor v
  have hi' := compare v d
  rw [loss,c] at lo'
  rw [loss,d] at u
  push_cast at lo' u
  rw [defect,a,b]
  exact le_antisymm (by linarith only [hi',u]) (by linarith only [lo',e])

end Coulomb.Octet
