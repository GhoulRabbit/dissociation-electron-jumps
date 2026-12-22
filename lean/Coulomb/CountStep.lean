import Coulomb.CountBound

noncomputable section
namespace Coulomb
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem combine {z : ι → E} (hz : Function.Injective z) (m a b : ι → ℤ)
    (hc : ∀ i, Bound (m i) (a i) (b i))
    (hw : Valid (interaction z fun i => ((b i - a i : ℤ) : ℝ))) :
    Bound (∑ i, m i) (∑ i, a i) (∑ i, b i) := by
  apply aggregate m a b hc
  · exact_mod_cast interaction_bound hz hw
  intro hu he
  have hu' : ∀ i, ((b i - a i : ℤ) : ℝ) ≠ 0 →
      ((b i - a i : ℤ) : ℝ) = 1 ∨ ((b i - a i : ℤ) : ℝ) = -1 := by
    exact_mod_cast hu
  have he' : (∑ i, ((b i - a i : ℤ) : ℝ))^2 = ∑ i, ((b i - a i : ℤ) : ℝ)^2 := by
    exact_mod_cast he
  exact_mod_cast signs_eq hz hw hu' he'

def LocalBound (l m a b : ℤ) := Bound m (a-l*m) (b-l*m)

theorem combine_shifted {z : ι → E} (hz : Function.Injective z)
    (l : ℤ) (m a b : ι → ℤ)
    (hc : ∀ i, LocalBound l (m i) (a i) (b i))
    (hw : Valid (interaction z fun i => ((b i - a i : ℤ) : ℝ))) :
    LocalBound l (∑ i, m i) (∑ i, a i) (∑ i, b i) := by
  unfold LocalBound
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply combine hz _ _ _ hc
  simp only [sub_sub_sub_cancel_right]
  exact hw

theorem jump {l m a b : ℤ} (hl : l = 0 ∨ l = 1)
    (h : LocalBound l m a b) (hab : a < b) :
    ∃ L, (L = 0 ∨ L = m) ∧ L ≤ a ∧ b ≤ L + m ∧
      (2 ≤ b - a → (b - a)^2 + 2 ≤ min (a + b - 2*L) (2*L + 2*m - a - b)
        ∧ min (a + b - 2*L) (2*L + 2*m - a - b) ≤ m) := by
  obtain ⟨h1,_,_,h4,_,_,h7⟩ := h
  refine ⟨l*m,by rcases hl with rfl|rfl <;> simp,by omega,by omega,fun hk => ?_⟩
  rw [sub_sub_sub_cancel_right] at h7
  have hs : 1 < (b-a)^2 := by nlinarith
  specialize h7 hs
  omega
end Coulomb
