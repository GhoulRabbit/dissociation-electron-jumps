import Coulomb.Filling

noncomputable section
namespace Coulomb

/-- Inputs are the classical margin, the restrictions to disjoint cells,
and the inequalities for insertions, extras and returning the IMS correction.
No hypothesis asserts either a tie or a jump of the molecular spectrum. -/
structure DimerData (B : Chain) (a n : ℕ) (d g p L : ℝ)
    (C : Calibration (B.pos n+1) d) (V : Radii → Spectrum) where
  length : 2*a = n+1
  last : B.sat n = false
  width : 0 < B.satellites (2*a)
  positive : 0 < d
  small : 100*d ≤ g
  scale : 0 < L
  slope : L*p + 13*d < 0
  cost : Phase → ℝ
  same : cost (solid false) = cost (solid true)
  ideal : ∀ x, cost (solid false) + g*B.defects x n ≤ cost x
  restricted : Radii → Phase → ℝ
  fill : ℝ
  extra : ℝ
  error : ℝ
  penalty : g ≤ L*(extra-p)
  margin : L*error ≤ d
  identity : ∀ r, (∀ j < B.pos n+1, r j ≤ C.grid j) → ∀ x,
    L*(restricted r x-p*B.number a x) = cost x + C.P r (B.pos n+1) x
  comparison : ∀ r, (∀ j < B.pos n+1, r j ≤ C.grid j) →
    Comparison (B.number a) (B.pos n+1) (restricted r) (V r) fill extra error

variable {B : Chain} {a n : ℕ} {d g p L : ℝ}
    {C : Calibration (B.pos n+1) d} {V : Radii → Spectrum}

def DimerData.ordered (D : DimerData B a n d g p L C V) :
    OrderedData B a n d g C (fun r => scaled (V r) p 0 L) where
  length := D.length
  last := D.last
  width := D.width
  positive := D.positive
  small := D.small
  cost := D.cost
  same := D.same
  ideal := D.ideal
  trial := by
    intro r hr b
    have t := (D.comparison r hr).trial (solid b)
    unfold scaled tilt
    rw [← D.identity r hr]
    linarith only [D.margin,mul_le_mul_of_nonneg_left t D.scale.le]
  localize := by
    intro r hr j hj
    obtain ⟨x,h,eq,low⟩ := (D.comparison r hr).localize j hj
    refine ⟨x,h,eq,?_⟩
    rw [← D.identity r hr]
    unfold scaled tilt
    have ej : (j:ℝ) = B.number a x + (h:ℝ) := by exact_mod_cast eq
    rw [ej]
    linarith only [mul_le_mul_of_nonneg_left low D.scale.le,
      mul_le_mul_of_nonneg_right D.penalty (Nat.cast_nonneg (α := ℝ) h)]

theorem dimer_jump (D : DimerData B a n d g p L C V) :
    ∃ r, (∀ j < B.pos n+1, r j ≤ C.grid j) ∧
      (∀ j : ℤ, 1 ≤ j → j ≤ 2*(a:ℤ)+B.satellites (2*a) → V r j < V r (j-1)) ∧
      ∃ μ : ℝ, μ < 0 ∧ |μ-p| * B.satellites (2*a) ≤ 13*d/L ∧
        ExactPair (V r) μ a ((a:ℤ)+B.satellites (2*a)) ∧
        TwoWells (V r) a ((a:ℤ)+B.satellites (2*a)) μ (g/(3*L)) := by
  obtain ⟨sz,r,hr,h⟩ := ordered_molecule D.ordered D.scale D.slope
  refine ⟨r,hr,?_,h⟩
  intro j h1 h2
  have hsz : (B.pos n:ℤ)+1 = 2*(a:ℤ)+B.satellites (2*a) := by exact_mod_cast sz
  exact (D.comparison r hr).binds j h1 (hsz.symm ▸ h2)
end Coulomb
