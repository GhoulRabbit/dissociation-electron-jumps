import Coulomb.Balance

noncomputable section
namespace Coulomb

/-- Sector energy at a reference slope, in the magnified units.
D is any nonnegative defect count including excess electrons. -/
structure Margins (F : ℤ → ℝ) (l u : ℤ) (A d g : ℝ) : Prop where
  lower_count : 0 ≤ l
  wider : l < u
  positive : 0 < d
  small : 100*d ≤ g
  trialL : F l ≤ A+d
  trialU : F u ≤ A+7*d
  patterns : ∀ n : ℤ, 0 ≤ n → ∃ D : ℝ, 0 ≤ D ∧
    (n ≠ l → n ≠ u → 1 ≤ D) ∧
    |(n:ℝ)-l| ≤ 2*((u:ℝ)-l)+D ∧
    A-6*d+(g-12*d)*D ≤ F n

def chord (F : ℤ → ℝ) (l u : ℤ) := (F u - F l) / ((u:ℝ)-l)
def tilt (F : ℤ → ℝ) (t : ℝ) (n : ℤ) := F n - t*n

variable {F : ℤ → ℝ} {l u : ℤ} {A d g : ℝ}

theorem secant_tie (h : l < u) :
    tilt F (chord F l u) l = tilt F (chord F l u) u := by
  have p : (0:ℝ) < (u:ℝ)-l := sub_pos.mpr (by exact_mod_cast h)
  have a : chord F l u * ((u:ℝ)-l) = F u - F l := div_mul_cancel₀ _ p.ne'
  unfold tilt
  linarith

theorem secant_size (h : Margins F l u A d g) :
    |chord F l u| * ((u:ℝ)-l) ≤ 13*d := by
  have a : 0 ≤ g-12*d := by linarith [h.positive,h.small]
  obtain ⟨x,hx,_,_,hl⟩ := h.patterns l h.lower_count
  obtain ⟨y,hy,_,_,hu⟩ := h.patterns u (h.lower_count.trans h.wider.le)
  have p : 0 < (u:ℝ)-l := sub_pos.mpr (by exact_mod_cast h.wider)
  rw [← abs_of_pos p, ← abs_mul, chord,div_mul_cancel₀ _ p.ne']
  obtain ⟨hl',hu'⟩ := And.intro (mul_nonneg a hx) (mul_nonneg a hy)
  exact abs_le.mpr ⟨by linarith [h.trialL,h.positive],by linarith [h.trialU]⟩

theorem secant_loss (h : Margins F l u A d g) {n : ℤ} {D : ℝ} (hd : 0 ≤ D)
    (hn : |(n:ℝ)-l| ≤ 2*((u:ℝ)-l)+D) :
    chord F l u * ((n:ℝ)-l) ≤ 26*d+13*d*D := by
  have hw : (1:ℝ) ≤ (u:ℝ)-l := by exact_mod_cast (show 1 ≤ u-l from by linarith [h.wider])
  have a := secant_size h
  have b : |chord F l u| ≤ 13*d :=
    (le_mul_of_one_le_right (abs_nonneg _) hw).trans a
  calc
    _ ≤ |chord F l u * ((n:ℝ)-l)| := le_abs_self _
    _ = |chord F l u| * |(n:ℝ)-l| := abs_mul _ _
    _ ≤ |chord F l u| * (2*((u:ℝ)-l)+D) :=
      mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right b hd]

theorem retie (h : Margins F l u A d g) (n : ℤ) (hn : 0 ≤ n) (hl : n ≠ l) (hu : n ≠ u) :
    tilt F (chord F l u) l + g/3 ≤ tilt F (chord F l u) n := by
  obtain ⟨D,hd,hd',hc,hf⟩ := h.patterns n hn
  have a : 0 ≤ g-25*d := by linarith [h.positive,h.small]
  have b := le_mul_of_one_le_right a (hd' hl hu)
  have c := secant_loss h hd hc
  unfold tilt
  linarith [h.small,h.trialL,h.positive]
end Coulomb
