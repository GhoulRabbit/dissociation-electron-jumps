import Coulomb.Intervals
noncomputable section
namespace Coulomb.Windows
open Finset

def pair (x : Phase) (i j : ℕ) : ℝ :=
  (spin x i:ℝ) * spin x j - (alt i:ℝ) * alt j

theorem add_column (x : Phase) (l r : ℕ) (h : l ≤ r) :
    surplus x l (r+1) = surplus x l r + ∑ i ∈ Ico l r, pair x i r := by
  have sq : (spin x r:ℝ)^2 = (alt r:ℝ)^2 := by
    unfold spin
    split <;> push_cast <;> ring
  unfold surplus charge pair
  rw [sum_Ico_succ_top h,sum_Ico_succ_top h,sum_sub_distrib,← sum_mul,← sum_mul]
  simp only [spin,solid,Bool.false_eq_true,ite_false] at sq ⊢
  push_cast at sq ⊢
  linarith

theorem half_square (x : Phase) (l r : ℕ) :
    (∑ j ∈ Ico l r, ∑ i ∈ Ico l j, pair x i j) = surplus x l r := by
  by_cases h : l ≤ r
  · induction r, h using Nat.le_induction with
    | base => simp [surplus,charge]
    | succ r h ih => rw [sum_Ico_succ_top h,ih,add_column x l r h]
  simp [surplus,charge,Ico_eq_empty_of_le (le_of_not_ge h)]

theorem mask (l r j : ℕ) (x : Phase) :
    (∑ i ∈ range j, if l ≤ i ∧ j ≤ r then pair x i j else 0) =
      if l ≤ j ∧ j ≤ r then ∑ i ∈ Ico l j, pair x i j else 0 := by
  by_cases h : j ≤ r
  · have w : (range j).filter (fun i => l ≤ i) = Ico l j := by
      ext i
      simp [and_comm]
    simp only [h,and_true,← sum_filter,w]
    split
    · rfl
    next e => simp [Ico_eq_empty_of_le (le_of_not_ge e)]
  simp [h]

theorem covered_energy (x : Phase) (n l r : ℕ) (hr : r < n) :
    (∑ j ∈ range n, ∑ i ∈ range j, if l ≤ i ∧ j ≤ r then pair x i j else 0) =
      surplus x l (r+1) := by
  have w : (range n).filter (fun j => l ≤ j ∧ j ≤ r) = Ico l (r+1) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp_rw [mask]
  rw [← sum_filter,w,half_square]

end Coulomb.Windows
