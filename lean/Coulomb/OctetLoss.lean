import Coulomb.OctetPrices

noncomputable section
namespace Coulomb.Octet

def slope (v : ℝ) := (energy right - (energy left - v))/2

/-- Twice the distance above the supporting line through counts 3 and 5. -/
def loss (v : ℝ) (S : Config) :=
  2 * value v S + (count S - 5 : ℝ) * (energy left - v) +
    (3 - count S : ℝ) * energy right

theorem left_value (v : ℝ) : value v left = energy left - v := by
  rw [value,ite_eq_left (by decide : (0:Site) ∈ left)]

theorem right_value (v : ℝ) : value v right = energy right := by
  rw [value,ite_eq_right (by decide : (0:Site) ∉ right),sub_zero]

theorem loss_eq (v : ℝ) (S : Config) : loss v S =
    2 * (value v S - slope v * count S - (value v left - slope v * count left)) := by
  rw [loss,left_value,reference.1,slope]
  push_cast
  ring

theorem endpoint_loss (S : Config) (q : ℤ) (h : 17000000000 ≤ lowerScore q S) :
    2/125 < loss (q/1000000000000) S := by
  have hw : (17000000000:ℝ) ≤ 2 * ((score S:ℝ) - if 0 ∈ S then (q:ℝ) else 0) +
      ((count S:ℝ)-5) * (1004807692307 - q) +
      (3 - (count S:ℝ)) * 3641081376624 := by
    unfold lowerScore at h
    split <;> rename_i hi <;> simp only [hi,ite_true,ite_false] at h <;> exact_mod_cast h
  have a := enclose left
  have b := enclose right
  rw [reference.2.2.1,budget_tied.1] at a
  rw [reference.2.2.2.1,budget_tied.2.1] at b
  norm_num at a b
  have hh : 0 ≤ (count S : ℝ) ∧ (count S : ℝ) ≤ 7 := by
    have h' : 0 ≤ count S ∧ count S ≤ 7 := by
      have hc : S.card ≤ 7 := by simpa [Site] using Finset.card_le_univ S
      unfold count
      omega
    exact_mod_cast h'
  have za : -15 ≤ ((count S : ℝ) - 5) * (1000000000000 * energy left - 1004807692307) := by
    nlinarith only [a.2,mul_nonneg hh.1 (sub_nonneg.mpr a.1)]
  have zb : -40 ≤ (3 - (count S : ℝ)) * (1000000000000 * energy right - 3641081376624) := by
    nlinarith only [b.2,mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr b.1)]
  unfold loss value
  split <;> rename_i hx <;> simp only [hx,ite_true,ite_false] at hw <;>
    linarith only [hw,za,zb,(enclose S).1]

theorem other_loss {S : Config} {v : ℝ} (h : lo ≤ v ∧ v ≤ hi)
    (l : S ≠ left) (r : S ≠ right) (w : S ∉ groupOne) (n : S ∉ groupTwo) :
    2/125 < loss v S := by
  obtain ⟨a,b⟩ := other_scores S l r w n
  have x := endpoint_loss S _ a
  have y := endpoint_loss S _ b
  have hv : 0.382 ≤ v ∧ v ≤ 0.406 := by
    constructor <;> linarith only [h,endpoints.1.1,endpoints.2.1.2]
  have affine (t : ℝ) : loss t S = loss 0 S +
      (5 - (count S:ℝ) - if 0 ∈ S then 2 else 0) * t := by
    unfold loss value
    split <;> ring
  rw [affine] at x y ⊢
  norm_num at x y
  rcases le_total 0 (5 - (count S:ℝ) - if 0 ∈ S then 2 else 0) with hp|hp
  · exact x.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left
      (by linarith only [hv.1]) hp) _)
  exact y.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left
    (by linarith only [hv.2]) hp) _)

end Coulomb.Octet
