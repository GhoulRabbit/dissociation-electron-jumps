import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section
namespace Coulomb
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def window (R : ℝ) (u : E) : ℝ := max (R - ‖u‖) 0

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem win_cont (R : ℝ) : Continuous (window (E := E) R) :=
  (continuous_const.sub continuous_norm).max continuous_const

omit [MeasurableSpace E] [BorelSpace E] in
theorem win_supp (R : ℝ) : HasCompactSupport (window (E := E) R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) R)
  intro x hx
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact max_eq_right (sub_nonpos.mpr hx.le)

def avg (R : ℝ) (z : E) : ℝ := ∫ u : E, window R u * |⟪u,z⟫|

theorem avg_eq (R : ℝ) {v w : E} (hw : ‖v‖ = ‖w‖) : avg R v = avg R w := by
  let e := (Submodule.span ℝ {v - w})ᗮ.reflection
  have he : e v = w := Submodule.reflection_sub hw
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun u => window R u * |⟪u,w⟫|)
  unfold avg
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with u
  change window R u * |⟪u,v⟫| = window R (e u) * |⟪e u,w⟫|
  rw [← he, e.inner_map_map]
  simp [window]

theorem avg_pos {R : ℝ} {v : E} (hv : ‖v‖ = 1) (hR : 1 < R) :
    0 < avg R v := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := v) ((win_cont R).mul ((continuous_id.inner continuous_const).abs))
  · exact (win_supp R).mul_right
  · intro x
    exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
  · simp [window, real_inner_self_eq_norm_sq, hv, max_eq_left (sub_pos.mpr hR).le,
      (sub_pos.mpr hR).ne']

theorem avg_norm (R : ℝ) {v : E} (hv : ‖v‖ = 1) (z : E) :
    avg R z = ‖z‖ * avg R v := by
  have hh : ‖(‖z‖ : ℝ) • v‖ = ‖z‖ := by simp [norm_smul, hv]
  rw [← avg_eq R hh]
  unfold avg
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [real_inner_smul_right, abs_mul, abs_norm]
  ring
end Coulomb
