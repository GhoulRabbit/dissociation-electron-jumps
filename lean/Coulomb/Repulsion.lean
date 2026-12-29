import Coulomb.Rectangle

noncomputable section
namespace Coulomb.Windows
open Finset

def coulomb (y : ℕ → ℝ) (n i j : ℕ) : ℝ :=
  if i = 0 ∨ n ≤ j then 0 else 1/(y j-y (i-1))

variable {y : ℕ → ℝ} {n l r : ℕ}

theorem coulomb_left (y : ℕ → ℝ) (n i : ℕ) : coulomb y n 0 i = 0 := by simp [coulomb]
theorem coulomb_right (y : ℕ → ℝ) (n i : ℕ) : coulomb y n i n = 0 := by simp [coulomb]

theorem inv_dif {p q t : ℝ} (hp : p < q) (hq : q < t) :
    1/(t-q)-1/(t-p) = (q-p)/((t-q)*(t-p)) := by
  have h := hp.trans hq
  have h1 := sub_pos.mpr hq
  have h2 := sub_pos.mpr h
  field_simp
  ring

theorem coulomb_rect (hy : StrictMono y) (hl : l < r) (hr : r < n) :
    0 < rectangle (coulomb y n) l r := by
  unfold rectangle
  have hq := hy hl
  rcases l with _|i
  · simp only [coulomb,not_le.mpr hr,zero_add,Nat.reduceEqDiff,or_false,
      true_or,ite_true,ite_false,Nat.sub_self,sub_zero]
    by_cases h : n ≤ r+1
    · simp [h]; exact hq
    have ht := hy (Nat.lt_succ_self r)
    have hx := sub_pos.mpr hq
    simpa [h] using sub_pos.mpr (one_div_lt_one_div_of_lt hx (sub_lt_sub_right ht _))
  · have hp := hy (Nat.lt_succ_self i)
    have h1 := sub_pos.mpr hq
    have h2 := sub_pos.mpr (hp.trans hq)
    have h3 := sub_pos.mpr hp
    simp only [coulomb,Nat.succ_ne_zero,not_le.mpr hr,false_or,ite_false,
      Nat.add_sub_cancel,inv_dif hp hq]
    by_cases h : n ≤ r+1
    · simp only [h,ite_true,sub_self,sub_zero]
      positivity
    have ht := hy (Nat.lt_succ_self r)
    simp only [h,ite_false,inv_dif hp (hq.trans ht)]
    apply sub_pos.mpr
    apply div_lt_div_of_pos_left h3 (mul_pos h1 h2)
    exact mul_lt_mul_of_pos_of_nonneg' (sub_lt_sub_right ht _) (sub_lt_sub_right ht _).le
      h2 (sub_nonneg.mpr (hq.trans ht).le)

theorem empty_window (x : Phase) (hr : r ≤ l) : surplus x l (r+1) = 0 := by
  rw [← half_square]
  apply sum_eq_zero
  intro j hj
  have := (mem_Ico.mp hj).2
  simp [Ico_eq_empty_of_le (show j ≤ l by omega)]

theorem chain_term (hy : StrictMono y) (x : Phase) (hr : r < n) :
    0 ≤ rectangle (coulomb y n) l r * surplus x l (r+1) := by
  rcases lt_or_ge l r with h|h
  · exact mul_nonneg (coulomb_rect hy h hr).le (surplus_nonneg x _ _)
  simp [empty_window x h]

theorem minimum (hy : StrictMono y) (n : ℕ) (x : Phase) :
    0 ≤ difference (coulomb y n) x n := by
  rw [window_formula (coulomb_left y n) (coulomb_right y n)]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ hr => chain_term hy x (mem_range.mp hr)

end Coulomb.Windows
