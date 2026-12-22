import Coulomb.Tune

noncomputable section
namespace Coulomb

abbrev Radii := ℕ → ℕ

/-- P r i is the residual on the first i positions with integer settings r,
and Q r i j is the residual on [i,j). All cuts are in the spatial order. -/
structure Calibration (m : ℕ) (d : ℝ) where
  P : Radii → ℕ → Phase → ℝ
  Q : Radii → ℕ → ℕ → Phase → ℝ
  grid : ℕ → ℕ
  nonneg : 0 ≤ d
  empty : ∀ r x, P r 0 x = 0
  past : ∀ i ≤ m, ∀ r s, (∀ j < i, r j = s j) → ∀ x, P r i x = P s i x
  within : ∀ i ≤ m, ∀ r x y, P r i (stitch i x y) = P r i x
  split : ∀ r, ∀ j ≤ m, (∀ a < j, r a ≤ grid a) → ∀ i ≤ j, ∀ x y,
    |P r j (stitch i x y) - P r i x - Q r i j y| ≤ d/2
  price : ℕ → ℕ → ℝ
  isolated : ∀ r, ∀ i < m, r i ≤ grid i →
    Q r i (i+1) (solid true) - Q r i (i+1) (solid false) = price i (r i)
  low : ∀ i < m, price i 0 ≤ -(2*d)
  high : ∀ i < m, 2*d ≤ price i (grid i)
  mesh : ∀ i < m, ∀ j < grid i, price i (j+1) - price i j ≤ d

variable {m : ℕ} {d : ℝ}

def imbalance (C : Calibration m d) (i : ℕ) (r : Radii) : ℝ :=
  C.P r i (solid true) - C.P r i (solid false)

theorem append_cost (C : Calibration m d) (i : ℕ) (hi : i < m) (r : Radii)
    (hr : ∀ j ≤ i, r j ≤ C.grid j) :
    |imbalance C (i+1) r - imbalance C i r - C.price i (r i)| ≤ d := by
  have s (b : Bool) := C.split r (i+1) hi (fun j hj => hr j (by omega)) i i.le_succ
    (solid b) (solid b)
  have e (b : Bool) : stitch i (solid b) (solid b) = solid b := by
    funext j; simp [stitch]
  have t := s true
  have f := s false
  rw [e] at t f
  rw [← C.isolated r i hi (hr i le_rfl)]
  unfold imbalance
  obtain ⟨h₁,h₂⟩ := abs_le.mp t
  obtain ⟨h₃,h₄⟩ := abs_le.mp f
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def toControls (C : Calibration m d) : Controls m d (imbalance C) where
  price := C.price
  grid := C.grid
  nonneg := C.nonneg
  empty := by intro r; simp [imbalance,C.empty]
  past := by
    intro i hi r s h
    unfold imbalance
    rw [C.past i hi r s h,C.past i hi r s h]
  low := C.low
  high := C.high
  mesh := C.mesh
  append := append_cost C

theorem balance (C : Calibration m d) :
    ∃ r, (∀ j < m, r j ≤ C.grid j) ∧ Nonempty (Pieces (C.P r m) m (2*d)) := by
  obtain ⟨r,hr,hp⟩ := prefix_tuning (toControls C)
  have hd := C.nonneg
  refine ⟨r,hr,⟨⟨C.P r,fun i => C.Q r i m,?_,C.within m le_rfl r,?_⟩⟩⟩
  · intro i hi x y
    exact (C.split r m le_rfl hr i hi x y).trans (by linarith)
  intro i hi b c
  have h := hp i hi
  unfold imbalance at h
  cases b <;> cases c <;> first
    | exact h
    | exact (abs_sub_comm _ _).trans_le h
    | rw [sub_self,abs_zero]; positivity

theorem balance_words (C : Calibration (m+1) d) :
    ∃ r, (∀ j < m+1, r j ≤ C.grid j) ∧
    ∀ x b, |C.P r (m+1) x - C.P r (m+1) (solid b)| ≤ 6*d*((turns x m : ℝ)+1) := by
  obtain ⟨r,h,⟨p⟩⟩ := balance C
  exact ⟨r,h,fun x b => (phase_cost p x b).trans (le_of_eq (by ring))⟩
end Coulomb
