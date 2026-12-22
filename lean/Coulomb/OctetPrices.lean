import Coulomb.OctetGeometry

noncomputable section
namespace Coulomb.Octet

def lo : ℝ := energy left + energy right - 2*energy withoutSite
def hi : ℝ := 2*energy withSite - energy left - energy right
def best : ℝ := energy withSite - energy withoutSite
def tent (v : ℝ) : ℝ := min (v - lo) (hi - v)

theorem midpoint : lo + hi = 2*best := by unfold lo hi best; ring

theorem endpoints :
    (0.3825280602 < lo ∧ lo < 0.3825280603) ∧
    (0.4057978006 < hi ∧ hi < 0.4057978007) ∧
    (0.3941629304 < best ∧ best < 0.3941629305) := by
  obtain ⟨_,_,a,b,c,d⟩ := reference
  obtain ⟨a',b',c',d'⟩ := budget_tied
  have l := enclose left
  have r := enclose right
  have y := enclose withSite
  have n := enclose withoutSite
  rw [a,a'] at l
  rw [b,b'] at r
  rw [c,c'] at y
  rw [d,d'] at n
  norm_num at l r y n
  unfold lo hi best
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [l,r,y,n]

def Window (v : ℝ) := lo < v ∧ v < hi

theorem admissible : Window (2/5) ∧ Window best := by
  obtain ⟨l,r,m⟩ := endpoints
  unfold Window
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem tent_best : tent best = (hi - lo)/2 := by
  rw [tent,min_eq_left (by linarith only [midpoint] : best-lo ≤ hi-best)]
  linarith only [midpoint]

theorem tent_old : tent (2/5) = hi - 2/5 := by
  obtain ⟨l,r,_⟩ := endpoints
  exact min_eq_right (by linarith)

theorem bound_old : 1/175 < tent (2/5) := by
  rw [tent_old]
  linarith only [endpoints.2.1.1]

theorem improvement : 2*tent (2/5) < tent best := by
  rw [tent_old,tent_best]
  linarith only [endpoints.1.2,endpoints.2.1.2]

theorem positive {v : ℝ} : 0 < tent v ↔ Window v := by
  simp [tent,Window,lt_min_iff]

theorem tent_ceiling (v : ℝ) : tent v < 3/250 := by
  have l := min_le_left (v-lo) (hi-v)
  have u := min_le_right (v-lo) (hi-v)
  unfold tent
  linarith only [l,u,endpoints.1.1,endpoints.2.1.2]

theorem tent_unique {v : ℝ} (h : v ≠ best) : tent v < tent best := by
  rw [tent_best]
  unfold tent
  rcases lt_or_gt_of_ne h with h|h
  · exact (min_le_left _ _).trans_lt (by linarith only [midpoint,h])
  exact (min_le_right _ _).trans_lt (by linarith only [midpoint,h])

end Coulomb.Octet
