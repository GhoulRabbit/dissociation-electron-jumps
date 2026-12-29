import Coulomb.PairSurplus
noncomputable section
namespace Coulomb.Windows
open Finset

/-- The first index of w is shifted by one. Its boundary row 0 and column n
vanish. Only entries w (i+1) j for i < j are used. -/
def rectangle (w : ℕ → ℕ → ℝ) (l r : ℕ) : ℝ :=
  (w (l+1) r - w l r) - (w (l+1) (r+1) - w l (r+1))

def difference (w : ℕ → ℕ → ℝ) (x : Phase) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range j, w (i+1) j * pair x i j

variable {w : ℕ → ℕ → ℝ} {n i j : ℕ}

theorem rect_sum (left : ∀ i, w 0 i = 0) (right : ∀ i, w i n = 0)
    (hj : j < n) (i : ℕ) :
    (∑ l ∈ range (i+1), ∑ r ∈ Ico j n, rectangle w l r) = w (i+1) j := by
  have h (l : ℕ) : (∑ r ∈ Ico j n, rectangle w l r) = w (l+1) j - w l j := by
    have e := sum_Ico_sub (fun r => w (l+1) r - w l r) hj.le
    simp only [rectangle,Finset.sum_sub_distrib,right] at e ⊢
    linarith
  simp_rw [h]
  rw [sum_range_sub (fun l => w l j),left,sub_zero]

theorem distribute (left : ∀ i, w 0 i = 0) (right : ∀ i, w i n = 0)
    (hj : j < n) (hi : i < j) (x : Phase) :
    w (i+1) j * pair x i j =
    ∑ l ∈ range n, ∑ r ∈ range n,
       rectangle w l r * (if l ≤ i ∧ j ≤ r then pair x i j else 0) := by
  have a : (range n).filter (fun l => l ≤ i) = range (i+1) := by
    ext k; simp only [mem_filter,mem_range]; omega
  have b : (range n).filter (fun r => j ≤ r) = Ico j n := by
    ext k; simp [and_comm]
  have main (l : ℕ) : (∑ r ∈ range n,
      rectangle w l r * (if l ≤ i ∧ j ≤ r then pair x i j else 0)) =
      if l ≤ i then (∑ r ∈ Ico j n, rectangle w l r) * pair x i j else 0 := by
    by_cases h : l ≤ i
    · simp only [h,true_and,ite_true,mul_ite,mul_zero,← sum_filter,b,sum_mul]
    simp [h]
  simp_rw [main]
  rw [← sum_filter,a,← sum_mul,rect_sum left right hj]

theorem window_formula (left : ∀ i, w 0 i = 0) (right : ∀ i, w i n = 0)
    (x : Phase) :
    difference w x n =
      ∑ l ∈ range n, ∑ r ∈ range n, rectangle w l r * surplus x l (r+1) := by
  let F (j i l r : ℕ) := rectangle w l r * (if l ≤ i ∧ j ≤ r then pair x i j else 0)
  have h j (hj : j ∈ range n) : (∑ i ∈ range j, w (i+1) j * pair x i j) =
      ∑ l ∈ range n, ∑ r ∈ range n, ∑ i ∈ range j, F j i l r := by
    refine Eq.trans (sum_congr rfl (fun i hi => distribute left right
      (mem_range.mp hj) (mem_range.mp hi) x)) ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_comm
  unfold difference
  rw [sum_congr rfl h,sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [← covered_energy x n l r (mem_range.mp hr)]
  simp only [F,mul_sum]
end Coulomb.Windows
