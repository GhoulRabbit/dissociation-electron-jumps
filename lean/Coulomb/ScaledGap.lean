import Coulomb.Realization

noncomputable section
namespace Coulomb

abbrev Spectrum := ℤ → ℝ

def ExactPair (E : Spectrum) (μ : ℝ) (l u : ℤ) : Prop :=
  ∀ n : ℤ, 0 ≤ n →
    ((∀ j : ℤ, 0 ≤ j → tilt E μ n ≤ tilt E μ j) ↔ n = l ∨ n = u)

def TwoWells (E : Spectrum) (l u : ℤ) (μ gap : ℝ) : Prop :=
  tilt E μ l = tilt E μ u ∧ ∀ n : ℤ, 0 ≤ n → n ≠ l → n ≠ u →
    tilt E μ l + gap ≤ tilt E μ n

variable {E : Spectrum} {l u : ℤ} {p b gap t L g d : ℝ}

theorem exactly_two (hl : 0 ≤ l) (hg : 0 < gap) (h : TwoWells E l u p gap) :
    ExactPair E p l u := by
  intro n hn
  constructor
  · intro a
    by_contra! hne
    linarith [a l hl,h.2 n hn hne.1 hne.2]
  have low : ∀ j, 0 ≤ j → tilt E p l ≤ tilt E p j := by
    intro j hj
    by_cases a : j = l
    · exact a ▸ le_rfl
    by_cases c : j = u
    · exact c.symm ▸ h.1.le
    linarith [h.2 j hj a c]
  rintro (rfl|rfl) j hj
  · exact low j hj
  rw [← h.1]
  exact low j hj

def scaled (E : Spectrum) (p b L : ℝ) (n : ℤ) : ℝ :=
  L*(tilt E p n - b)

theorem unscale (hL : 0 < L) (n : ℤ) :
    tilt (scaled E p b L) t n = L*(tilt E (p+t/L) n - b) := by
  unfold tilt scaled
  unfold tilt
  field_simp
  ring

theorem physical_gap (hL : 0 < L) (h : TwoWells (scaled E p b L) l u t (g/3)) :
    TwoWells E l u (p+t/L) (g/(3*L)) := by
  constructor
  · have e := h.1
    rw [unscale hL,unscale hL] at e
    linarith [mul_left_cancel₀ hL.ne' e]
  intro n hn hl hu
  have a := h.2 n hn hl hu
  rw [unscale hL,unscale hL] at a
  refine le_of_mul_le_mul_left ?_ hL
  have b0 : L*(g/(3*L)) = g/3 := by field_simp; ring
  rw [mul_add,b0]
  linarith

theorem physical_pair {m : ℕ} {C : Calibration (m+1) d} {V : Radii → Spectrum}
    (H : Realization C (fun r => scaled (V r) p b L) l u g)
    (hL : 0 < L) (hp : L*p+13*d < 0) :
    ∃ r, (∀ j < m+1, r j ≤ C.grid j) ∧ ∃ μ : ℝ, μ < 0 ∧
      |μ-p| * ((u:ℝ)-l) ≤ 13*d/L ∧
      ExactPair (V r) μ l u ∧ TwoWells (V r) l u μ (g/(3*L)) := by
  obtain ⟨r,hr,hs,he,hf⟩ := realized H
  let t := chord (scaled (V r) p b L) l u
  have w : (1:ℝ) ≤ (u:ℝ)-l := by exact_mod_cast (show 1 ≤ u-l from by linarith [H.wider])
  have he' : TwoWells (scaled (V r) p b L) l u t (g/3) := ⟨he,hf⟩
  have z := physical_gap hL he'
  have hg : 0 < g := by linarith [H.positive,H.small]
  refine ⟨r,hr,p+t/L,?_,?_,exactly_two H.lower_count (by positivity) z,z⟩
  · have h : t ≤ 13*d :=
      (le_abs_self t).trans ((le_mul_of_one_le_right (abs_nonneg t) w).trans hs)
    have v : t/L < -p := (div_lt_iff₀ hL).mpr (by linarith)
    linarith
  · rw [add_sub_cancel_left,abs_div,abs_of_pos hL,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hs hL.le
end Coulomb
