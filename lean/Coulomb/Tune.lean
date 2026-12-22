import Coulomb.Prefixes

noncomputable section
namespace Coulomb

theorem grid_point {n : ℕ} (p : ℕ → ℝ) {x d : ℝ}
    (hd : 0 ≤ d) (h₀ : p 0 ≤ x) (h₁ : x ≤ p n)
    (step : ∀ j < n, p (j+1) - p j ≤ d) :
    ∃ j ≤ n, |p j - x| ≤ d := by
  induction n with
  | zero =>
    exact ⟨0, le_rfl, by rw [le_antisymm h₀ h₁,sub_self,abs_zero]; exact hd⟩
  | succ i ih =>
    rcases le_total x (p i) with a|a
    · obtain ⟨j,b,c⟩ := ih a (fun j hj => step j (by omega))
      exact ⟨j,by omega,c⟩
    exact ⟨i+1, le_rfl, abs_le.mpr ⟨by linarith, by linarith [step i i.lt_succ_self]⟩⟩

/-- The signed isolated contribution is tunable on a finite grid.
Changing later radii leaves the energy of the truncated system fixed. -/
structure Controls (m : ℕ) (d : ℝ) (D : ℕ → (ℕ → ℕ) → ℝ) where
  grid : ℕ → ℕ
  price : ℕ → ℕ → ℝ
  nonneg : 0 ≤ d
  empty : ∀ r, D 0 r = 0
  past : ∀ i ≤ m, ∀ r s, (∀ j < i, r j = s j) → D i r = D i s
  low : ∀ i < m, price i 0 ≤ -(2*d)
  high : ∀ i < m, 2*d ≤ price i (grid i)
  mesh : ∀ i < m, ∀ j < grid i, price i (j+1) - price i j ≤ d
  append : ∀ i < m, ∀ r, (∀ j ≤ i, r j ≤ grid j) →
    |D (i+1) r - D i r - price i (r i)| ≤ d

variable {m : ℕ} {d : ℝ} {D : ℕ → (ℕ → ℕ) → ℝ}

theorem prefix_tuning (C : Controls m d D) :
    ∃ r, (∀ j < m, r j ≤ C.grid j) ∧ ∀ i ≤ m, |D i r| ≤ 2*d := by
  suffices ∀ n ≤ m, ∃ r, (∀ j < n, r j ≤ C.grid j) ∧
      ∀ i ≤ n, |D i r| ≤ 2*d from this m le_rfl
  have hd := C.nonneg
  intro n hn
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => Nat.zero_le _, ?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,C.empty,abs_zero]
    positivity
  | succ n ih =>
    have hnm : n < m := hn
    obtain ⟨r,hr,hdif⟩ := ih hnm.le
    obtain ⟨b₁,b₂⟩ := abs_le.mp (hdif n le_rfl)
    obtain ⟨j,hj,hsmall⟩ := grid_point (C.price n) (x := -D n r) hd
      (by linarith [C.low n hnm]) (by linarith [C.high n hnm]) (C.mesh n hnm)
    let s := Function.update r n j
    have past (i) (hi : i ≤ n) : D i s = D i r := by
      apply C.past i (by omega)
      exact fun l hl => Function.update_of_ne (by omega : l ≠ n) j r
    have hg (i) (hi : i ≤ n) : s i ≤ C.grid i := by
      rcases eq_or_ne i n with rfl|a
      · simpa [s] using hj
      rw [show s i = r i from Function.update_of_ne a j r]
      exact hr i (by omega)
    refine ⟨s, fun i h => hg i (by omega), ?_⟩
    intro i hi
    rcases eq_or_ne i (n+1) with rfl|h
    · have h := C.append n hnm s hg
      rw [past n le_rfl,show s n = j from Function.update_self n j r] at h
      obtain ⟨t₁,t₂⟩ := abs_le.mp h
      obtain ⟨a₁,a₂⟩ := abs_le.mp hsmall
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [past i (by omega)]
    exact hdif i (by omega)
end Coulomb
