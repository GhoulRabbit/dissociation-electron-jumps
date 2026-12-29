import Coulomb.UpperBound

noncomputable section
namespace Coulomb
open Finset

abbrev Phase := ℕ → Bool

def solid (b : Bool) : Phase := fun _ => b

def stitch (i : ℕ) (x y : Phase) : Phase :=
  fun j => if j < i then x j else y j

def turns (x : Phase) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if x i = x (i+1) then 0 else 1

/-- A cut index is the number of sites on the left. Values outside the
active interval are ignored. The intervals need no translation symmetry. -/
structure Pieces (R : Phase → ℝ) (m : ℕ) (e : ℝ) where
  left : ℕ → Phase → ℝ
  right : ℕ → Phase → ℝ
  split : ∀ i ≤ m, ∀ x y, |R (stitch i x y) - left i x - right i y| ≤ e
  full : ∀ x y, R (stitch m x y) = R x
  close : ∀ i ≤ m, ∀ b c, |left i (solid b) - left i (solid c)| ≤ e

variable {R : Phase → ℝ} {m n : ℕ} {e : ℝ}

theorem prefix_cost (P : Pieces R m e) (hi : n ≤ m) (b c : Bool) (x : Phase) :
    |R (stitch n (solid b) x) - R (stitch n (solid c) x)| ≤ 3*e := by
  obtain ⟨a₁,a₂⟩ := abs_le.mp (P.split n hi (solid b) x)
  obtain ⟨b₁,b₂⟩ := abs_le.mp (P.split n hi (solid c) x)
  obtain ⟨c₁,c₂⟩ := abs_le.mp (P.close n hi b c)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem one_more (i : ℕ) (x : Phase) :
    stitch i (solid (x i)) x = stitch (i+1) (solid (x i)) x := by
  funext j
  rcases lt_trichotomy j i with a|rfl|a
  · simp [stitch, a, a.trans i.lt_succ_self]
  · simp [stitch, solid]
  simp [stitch, not_lt.mpr a.le, not_lt.mpr (show i+1 ≤ j from a)]

theorem telescope_prefixes (P : Pieces R m e) (x : Phase) (hn : n ≤ m) :
    |R x - R (stitch n (solid (x n)) x)| ≤ 3*e*(turns x n : ℝ) := by
  induction n with
  | zero =>
    have h : stitch 0 (solid (x 0)) x = x := by funext j; simp [stitch]
    simp [h,turns]
  | succ n ih =>
    have h := ih (by omega)
    rw [one_more] at h
    simp only [turns,sum_range_succ,Nat.cast_add] at h ⊢
    by_cases q : x n = x (n+1)
    · rw [q] at h
      simpa [q] using h
    have t := prefix_cost P hn (x n) (x (n+1)) x
    simp only [ite_eq_right q, Nat.cast_one, mul_add, mul_one]
    exact (abs_sub_le _ _ _).trans (add_le_add h t)

theorem phase_cost (P : Pieces R (n+1) e) (x : Phase) (b : Bool) :
    |R x - R (solid b)| ≤ 3*e*((turns x n : ℝ)+1) := by
  have h := telescope_prefixes P x (Nat.le_succ n)
  rw [one_more, P.full] at h
  have t := prefix_cost P (le_refl (n+1)) (x n) b x
  rw [P.full,P.full] at t
  rw [mul_add,mul_one]
  exact (abs_sub_le _ _ _).trans (add_le_add h t)
end Coulomb
