import Coulomb.Cuts

noncomputable section
namespace Coulomb
open Finset
variable {ι : Type*} [DecidableEq ι]

def edge (w : ι → ι → ℝ) (A : Finset ι) (i j : ι) :=
  if i ∈ A ∧ j ∉ A then w i j else 0

theorem flip_atom (w : ι → ι → ℝ) {A : Finset ι} {x y : ι}
    (hx : x ∉ A) (hy : y ∉ A) (hn : x ≠ y) (i j : ι) :
    edge w (insert x A) i j + edge w (insert y A) i j -
      edge w A i j - edge w (insert y (insert x A)) i j =
      (if i = x then if j = y then w x y else 0 else 0) +
      (if i = y then if j = x then w y x else 0 else 0) := by
  by_cases hi : i = x
  · subst i
    by_cases hj : j = x
    · subst j
      simp [edge, hx, hy, hn, Ne.symm hn]
    by_cases hk : j = y
    · subst j
      simp [edge, hx, hy, hn, Ne.symm hn]
    simp [edge, hx, hy, hn, hj, hk]
  by_cases hi' : i = y
  · subst i
    by_cases hj : j = x
    · subst j
      simp [edge, hx, hy, hn, Ne.symm hn]
    by_cases hk : j = y
    · subst j
      simp [edge, hx, hy, hn, Ne.symm hn]
    simp [edge, hx, hy, hn, hj, hk, Ne.symm hn]
  by_cases hj : j = x
  · subst j
    simp [edge, hx, hi, hi', hn]
  by_cases hk : j = y
  · subst j
    simp [edge, hy, hi, hi', Ne.symm hn]
  simp only [edge, mem_insert, hi, hi', hj, hk, false_or, if_false]
  ring

variable [Fintype ι]

theorem flip {w : ι → ι → ℝ} (hs : ∀ i j, w i j = w j i)
    {A : Finset ι} {x y : ι} (hx : x ∉ A) (hy : y ∉ A) (hn : x ≠ y) :
    cut w (insert x A) + cut w (insert y A) - cut w A -
    cut w (insert y (insert x A)) = 2 * w x y := by
  have eq (D : Finset ι) : cut w D = ∑ i, ∑ j, edge w D i j := rfl
  simp only [eq, ← sum_add_distrib, ← sum_sub_distrib]
  simp_rw [flip_atom w hx hy hn]
  simp [sum_add_distrib, hs y x, two_mul]
end Coulomb
