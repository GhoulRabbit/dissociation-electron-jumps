import Coulomb.SectorLimit

noncomputable section
namespace Coulomb

/-- Exactness on the legal sectors plus saturation gives exactness globally. -/
theorem flat_lift {E r : Spectrum} {p μ w c : ℝ} {M l u : ℤ}
    (φ : ℤ → ℤ) (h : Exposes r M l u p)
    (hm : 0 ≤ M) (hl : 0 ≤ φ l) (_hu : 0 ≤ φ u)
    (cover : ∀ j, 0 ≤ j → j ≤ 2*M → ∃ k, -M ≤ k ∧ k ≤ M ∧ j = φ k)
    (hμ : μ < 0) (hw : 0 < w) (sat : ∀ j, 2*M < j → E j = E (2*M))
    (eq : ∀ k, tilt r p k = w*(tilt E μ (φ k) - c)) :
    ExactPair E μ (φ l) (φ u) := by
  have e := h.1
  rw [eq,eq] at e
  have tie : tilt E μ (φ l) = tilt E μ (φ u) :=
    sub_left_injective (mul_left_cancel₀ hw.ne' e)
  have finite (j : ℤ) (hj : 0 ≤ j) (hi : j ≤ 2*M) :
      j = φ l ∨ j = φ u ∨ tilt E μ (φ l) < tilt E μ j := by
    obtain ⟨k,hk1,hk2,rfl⟩ := cover j hj hi
    by_cases a : k = l
    · exact Or.inl (congrArg φ a)
    by_cases b : k = u
    · exact Or.inr (Or.inl (congrArg φ b))
    have g := h.2 k hk1 hk2 a b
    rw [eq,eq] at g
    exact Or.inr (Or.inr (by linarith only [lt_of_mul_lt_mul_left g hw.le]))
  have low (j : ℤ) (hj : 0 ≤ j) (hi : j ≤ 2*M) :
      tilt E μ (φ l) ≤ tilt E μ j := by
    rcases finite j hj hi with rfl|rfl|h'
    · exact le_rfl
    · exact tie.le
    exact h'.le
  have tail (j : ℤ) (hj : 2*M < j) : tilt E μ (φ l) < tilt E μ j := by
    refine (low (2*M) (by omega) le_rfl).trans_lt ?_
    unfold tilt
    rw [sat j hj]
    exact sub_lt_sub_left (mul_lt_mul_of_neg_left (by exact_mod_cast hj) hμ) _
  intro j h0
  constructor
  · intro hj
    rcases le_or_gt j (2*M) with hi|hi
    · rcases finite j h0 hi with h1|h2|h3
      · exact Or.inl h1
      · exact Or.inr h2
      exact False.elim (not_lt.mpr (hj _ hl) h3)
    exact False.elim (not_lt.mpr (hj _ hl) (tail j hi))
  intro h'
  have hj : tilt E μ j = tilt E μ (φ l) := by
    rcases h' with rfl|rfl
    · rfl
    exact tie.symm
  rw [hj]
  intro i hi
  rcases le_or_gt i (2*M) with t|t
  · exact low i hi t
  exact (tail i t).le
end Coulomb
