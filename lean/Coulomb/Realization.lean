import Coulomb.Retie

noncomputable section
namespace Coulomb

variable {m : ℕ} {l u : ℤ} {d g : ℝ}

/-- Information about the classical words and about the operation of
discarding excess particles in a localization cell. F is a sector energy
with the reference slope and the common energy subtracted. -/
structure Realization (C : Calibration (m+1) d) (F : Radii → ℤ → ℝ)
    (l u : ℤ) (g : ℝ) where
  lower_count : 0 ≤ l
  wider : l < u
  positive : 0 < d
  small : 100*d ≤ g
  cost : Phase → ℝ
  count : Phase → ℤ
  defects : Phase → ℕ
  same : cost (solid false) = cost (solid true)
  turn_bound : ∀ x, turns x m ≤ 2*defects x
  count_bound : ∀ x, |(count x : ℝ)-l| ≤ 2*((u:ℝ)-l) + defects x
  rigid : ∀ x, defects x = 0 → count x = l ∨ count x = u
  ideal : ∀ x, cost (solid false) + g*defects x ≤ cost x
  trial : ∀ r, (∀ j < m+1, r j ≤ C.grid j) → ∀ b : Bool,
    F r (if b then u else l) ≤ cost (solid b) + C.P r (m+1) (solid b) + d
  localize : ∀ r, (∀ j < m+1, r j ≤ C.grid j) → ∀ n : ℤ, 0 ≤ n →
    ∃ x, ∃ a : ℕ, n = count x + a ∧ cost x + C.P r (m+1) x + g*a ≤ F r n

variable {C : Calibration (m+1) d} {F : Radii → ℤ → ℝ}

theorem margins_for (H : Realization C F l u g) {r : Radii} (hr : ∀ j < m+1, r j ≤ C.grid j)
    (h : ∀ x b, |C.P r (m+1) x - C.P r (m+1) (solid b)| ≤ 6*d*((turns x m : ℝ)+1)) :
    Margins (F r) l u (H.cost (solid false)+C.P r (m+1) (solid false)) d g := by
  refine ⟨H.lower_count,H.wider,H.positive,H.small,H.trial r hr false,?_,?_⟩
  · have a := H.trial r hr true
    have t := (abs_le.mp (h (solid true) false)).2
    simp [turns,solid] at t
    simp only [ite_true] at a
    linarith [H.same]
  intro n hn
  obtain ⟨x,a,eq,low⟩ := H.localize r hr n hn
  refine ⟨((H.defects x:ℝ)+a),by positivity,?_,?_,?_⟩
  · intro hl hu
    have hh : 1 ≤ H.defects x + a := by
      by_contra! h0
      rcases H.rigid x (by omega) with h1|h1 <;> omega
    exact_mod_cast hh
  · rw [eq]
    push_cast
    obtain ⟨p,q⟩ := abs_le.mp (H.count_bound x)
    have hx : (0:ℝ) ≤ a := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf := (abs_le.mp (h x false)).1
  have hd : 0 ≤ d := H.positive.le
  have hw : (turns x m : ℝ) ≤ 2*H.defects x := by exact_mod_cast H.turn_bound x
  have h1 := mul_le_mul_of_nonneg_left hw hd
  have h2 : 0 ≤ d*a := by positivity
  linarith [H.ideal x]

theorem realized (H : Realization C F l u g) :
    ∃ r, (∀ j < m+1, r j ≤ C.grid j) ∧
      |chord (F r) l u| * ((u:ℝ)-l) ≤ 13*d ∧
      tilt (F r) (chord (F r) l u) l = tilt (F r) (chord (F r) l u) u ∧
      ∀ n : ℤ, 0 ≤ n → n ≠ l → n ≠ u →
        tilt (F r) (chord (F r) l u) l + g/3 ≤ tilt (F r) (chord (F r) l u) n := by
  obtain ⟨r,hr,h⟩ := balance_words C
  have hm := margins_for H hr h
  exact ⟨r,hr,secant_size hm,secant_tie H.wider,retie hm⟩

end Coulomb
