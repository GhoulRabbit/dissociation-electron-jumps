import Coulomb.Allocation
noncomputable section
namespace Coulomb
open Finset Filter
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]

theorem diff_one (a : ι → ℤ) (f : ι → ℤ → ℝ) (j : ι) (k : ℤ) :
    (∑ i, f i (a i)) - ∑ i, f i (Function.update a j k i) = f j (a j) - f j k := by
  rw [← sum_sub_distrib, sum_eq_single j]
  · rw [Function.update_self]
  · intro i _ h
    rw [Function.update_of_ne h,sub_self]
  simp

theorem descend {z : ι → E} {m a : ι → ℤ} {d : Series} {F : ι → Energy} {μ : Series}
    (ha : Fits m a) (pa : Priced z m d F μ a) (j : ι) (u : Series)
    (hd : ∀ᶠ t in atTop, 0 < d t)
    (hu : ∀ᶠ t in atTop, 0 ≤ u t)
    (hs : Tendsto (fun t => u t / d t) atTop (nhds 0)) :
    Near u (F j) μ (m j) (a j) := by
  intro k hk ε hε
  let b := Function.update a j k
  have hb : Fits m b := by
    intro i
    by_cases h : i = j
    · simpa [b,h] using hk
    simpa [b,h] using ha i
  let C := potential z m b + 1 - potential z m a
  have hl : Tendsto (fun t => u t / d t * C) atTop (nhds 0) := by
    simpa only [zero_mul] using hs.mul_const C
  filter_upwards [pa _ hb 1 zero_lt_one,hd,hu,hl.eventually (gt_mem_nhds hε)]
    with t hp hdt hut hc
  have he := diff_one a (scaleSites d F μ t) j k
  have ht : d t * (grand (F j) μ t (a j) - grand (F j) μ t k) ≤ C := by
    rw [mul_sub]
    change scaleSites d F μ t j (a j) - scaleSites d F μ t j k ≤ C
    rw [← he]
    unfold totalCost at hp
    dsimp only [C,b] at hp ⊢
    linarith only [hp]
  calc
    _ = u t / d t * (d t * (grand (F j) μ t (a j) - grand (F j) μ t k)) := by
      rw [← mul_assoc,div_mul_cancel₀ _ hdt.ne']
    _ ≤ u t / d t * C := mul_le_mul_of_nonneg_left ht (div_nonneg hut hdt.le)
    _ ≤ ε := le_of_lt hc

theorem near_sub {d μ : Series} {e : Energy} {m a : ℤ} (h : Near d e μ m a)
    {φ : ℕ → ℕ} (hp : StrictMono φ) :
    Near (d ∘ φ) (e ∘ φ) (μ ∘ φ) m a :=
  fun n hn ε hε => hp.tendsto_atTop.eventually (h n hn ε hε)
end Coulomb
