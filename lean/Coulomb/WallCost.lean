import Coulomb.Repulsion

noncomputable section
namespace Coulomb.Windows
open Finset

variable {y : ℕ → ℝ} {n : ℕ}

theorem pair_wall (x : Phase) (i : ℕ) (h : x i ≠ x (i+1)) :
    surplus x i (i+1+1) = 2 := by
  apply single_wall x i (i+1) (i+1+1) (by omega) (by omega)
    (by omega) (by omega) (x i)
  · intro j hj
    rw [show j = i by rw [mem_Ico] at hj; omega]
  intro j hj
  rw [show j = i+1 by rw [mem_Ico] at hj; omega]
  exact Bool.eq_not_of_ne (Ne.symm h)

theorem length_two (hy : StrictMono y) (x : Phase) (c : ℝ)
    (h : ∀ i < n, c ≤ 2*rectangle (coulomb y (n+1)) i (i+1)) :
    c*turns x n ≤ difference (coulomb y (n+1)) x (n+1) := by
  rw [window_formula (coulomb_left y _) (coulomb_right y _),turns,Nat.cast_sum,mul_sum]
  let w := coulomb y (n+1)
  have claim (l : ℕ) (hl : l ∈ range n) :
      c * (↑(if x l = x (l+1) then 0 else 1 : ℕ) : ℝ) ≤
      ∑ r ∈ range (n+1), rectangle w l r * surplus x l (r+1) := by
    have hl' := mem_range.mp hl
    by_cases e : x l = x (l+1)
    · rw [if_pos e,Nat.cast_zero,mul_zero]
      exact sum_nonneg fun _ hr => chain_term hy x (mem_range.mp hr)
    rw [if_neg e,Nat.cast_one,mul_one]
    refine le_trans ?_ (single_le_sum (f := fun r => rectangle w l r * surplus x l (r+1))
      (fun r hr => chain_term hy x (mem_range.mp hr)) (mem_range.mpr (show l+1 < n+1 by omega)))
    dsimp only
    rw [pair_wall x l e,mul_comm]
    exact h l hl'
  refine le_trans (sum_le_sum claim) ?_
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (sum_nonneg fun _ hr => chain_term hy x (mem_range.mp hr))

theorem alternating_only (hy : StrictMono y) (x : Phase)
    (h : difference (coulomb y (n+1)) x (n+1) = 0) :
    ∀ i ≤ n, x i = x 0 := by
  apply Chain.flat_word
  rw [window_formula (coulomb_left y _) (coulomb_right y _)] at h
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  have hb : i+1 < n+1 := by omega
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun (_ : ℕ) _ => sum_nonneg fun _ hr => chain_term hy x (mem_range.mp hr))).mp
    h i (mem_range.mpr (by omega))
  have ht := (sum_eq_zero_iff_of_nonneg
    (fun _ hr => chain_term hy x (mem_range.mp hr))).mp hz (i+1) (mem_range.mpr hb)
  split
  · rfl
  next hne =>
    rw [pair_wall x i hne] at ht
    exact False.elim (ne_of_gt (mul_pos (coulomb_rect hy (Nat.lt_succ_self i) hb)
      (by norm_num : (0:ℝ) < 2)) ht)
end Coulomb.Windows
