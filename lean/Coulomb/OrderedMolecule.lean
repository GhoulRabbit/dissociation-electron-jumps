import Coulomb.Occupations

noncomputable section
namespace Coulomb

/-- The chain has 2a sites with last index n. Satellites follow their hosts.
The analytic hypotheses are split into classical and quantum inequalities.
No assumptions on the count or the number of phase changes of a word are needed. -/
structure OrderedData (B : Chain) (a n : ℕ) (d g : ℝ)
    (C : Calibration (B.pos n+1) d) (F : Radii → Spectrum) where
  length : 2*a = n+1
  last : B.sat n = false
  width : 0 < B.satellites (2*a)
  positive : 0 < d
  small : 100*d ≤ g
  cost : Phase → ℝ
  same : cost (solid false) = cost (solid true)
  ideal : ∀ x, cost (solid false) + g*B.defects x n ≤ cost x
  trial : ∀ r, (∀ j < B.pos n+1, r j ≤ C.grid j) → ∀ b : Bool,
    F r (B.number a (solid b)) ≤ cost (solid b) + C.P r (B.pos n+1) (solid b) + d
  localize : ∀ r, (∀ j < B.pos n+1, r j ≤ C.grid j) → ∀ j : ℤ, 0 ≤ j →
    ∃ x, ∃ h : ℕ, j = B.number a x + h ∧ cost x + C.P r (B.pos n+1) x + g*h ≤ F r j

variable {B : Chain} {a n : ℕ} {d g p b L : ℝ}
    {C : Calibration (B.pos n+1) d} {F : Radii → Spectrum}

theorem Chain.solid_number (b : Bool) :
    B.number a (solid b) = if b then (a:ℤ)+B.satellites (2*a) else a := by
  cases b <;> simp [Chain.number,Chain.paired,Chain.onPair,Chain.sample,solid,
    Chain.picked,Chain.satellites]

def ordered_realization (H : OrderedData B a n d g C F) :
    Realization C F a ((a:ℤ)+B.satellites (2*a)) g where
  lower_count := by positivity
  wider := by simpa using H.width
  positive := H.positive
  small := H.small
  cost := H.cost
  count := B.number a
  defects := fun x => B.defects x n
  same := H.same
  turn_bound := fun x => B.turns_to_defects x n
  count_bound := by
    intro x
    have h := B.number_bound a n H.length x
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (B.satellites (2*a))]
  rigid := B.number_rigid a n H.length H.last
  ideal := H.ideal
  trial := by
    intro r h t
    simpa only [Chain.solid_number] using H.trial r h t
  localize := H.localize

theorem ordered_molecule {V : Radii → Spectrum}
    (H : OrderedData B a n d g C (fun r => scaled (V r) p b L))
    (hL : 0 < L) (hp : L*p+13*d < 0) :
    B.pos n+1 = 2*a+B.satellites (2*a) ∧
    ∃ r, (∀ j < B.pos n+1, r j ≤ C.grid j) ∧ ∃ μ : ℝ, μ < 0 ∧
      |μ-p| * B.satellites (2*a) ≤ 13*d/L ∧
      ExactPair (V r) μ a ((a:ℤ)+B.satellites (2*a)) ∧
      TwoWells (V r) a ((a:ℤ)+B.satellites (2*a)) μ (g/(3*L)) := by
  constructor
  · have h := B.pos_add (2*a)
    rw [H.length,B.step,H.last] at h
    simpa [H.length] using h
  obtain ⟨r,hr,μ,hm,hs,h1,h2⟩ := physical_pair (ordered_realization H) hL hp
  exact ⟨r,hr,μ,hm,by simpa using hs,h1,h2⟩
end Coulomb
