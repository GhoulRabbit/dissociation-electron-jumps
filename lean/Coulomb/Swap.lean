import Coulomb.CutPairs

noncomputable section
namespace Coulomb
open Finset
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]

def takeFrom (A : Finset ι) (a b : ι → ℤ) (i : ι) : ℤ :=
  if i ∈ A then b i else a i

def charge (m a : ι → ℤ) (i : ι) : ℝ := ((m i - a i : ℤ) : ℝ)

theorem swap_edge (z : ι → E) (m a b : ι → ℤ) (A : Finset ι) (i j : ι) :
    interaction z (charge m (takeFrom A a b)) i j +
    interaction z (charge m (takeFrom A b a)) i j -
    interaction z (charge m a) i j - interaction z (charge m b) i j =
      -(edge (interaction z (charge b a)) A i j + edge (interaction z (charge b a)) A j i) := by
  unfold edge interaction charge takeFrom
  rw [norm_sub_rev (z j)]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp only [hi,hj,true_and,false_and,not_true,not_false_eq_true,ite_true,ite_false] <;>
    push_cast <;> ring

variable [Fintype ι]

def potential (z : ι → E) (m a : ι → ℤ) : ℝ :=
  (∑ i, ∑ j, interaction z (charge m a) i j) / 2

theorem swap_charge (z : ι → E) (m a b : ι → ℤ) (A : Finset ι) :
    potential z m (takeFrom A a b) + potential z m (takeFrom A b a)
    - potential z m a - potential z m b = -cut (interaction z (charge b a)) A := by
  unfold potential
  rw [← add_div,← sub_div,← sub_div]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  simp_rw [swap_edge z m a b A]
  simp only [sum_neg_distrib,sum_add_distrib]
  let w := interaction z (charge b a)
  have rev : (∑ i, ∑ j, edge w A j i) = (∑ i, ∑ j, edge w A i j) := sum_comm
  rw [rev]
  have eq : (∑ i, ∑ j, edge w A i j) = cut w A := rfl
  rw [eq]
  change -(cut w A + cut w A) / 2 = -cut w A
  ring

def totalCost (z : ι → E) (m : ι → ℤ) (f : ι → ℤ → ℝ) (a : ι → ℤ) :=
  (∑ i, f i (a i)) + potential z m a

theorem swap_cost (z : ι → E) (m : ι → ℤ) (f : ι → ℤ → ℝ) (a b : ι → ℤ)
    (A : Finset ι) :
    totalCost z m f (takeFrom A a b) + totalCost z m f (takeFrom A b a)
    - totalCost z m f a - totalCost z m f b = -cut (interaction z (charge b a)) A := by
  have hi : (∑ i, f i (takeFrom A a b i)) + (∑ i, f i (takeFrom A b a i)) =
      (∑ i, f i (a i)) + (∑ i, f i (b i)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : i ∈ A <;> simp [takeFrom,h,add_comm]
  unfold totalCost
  linarith only [hi,swap_charge z m a b A]
end Coulomb
