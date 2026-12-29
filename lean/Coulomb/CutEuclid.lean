import Coulomb.Cuts
import Coulomb.CutAverage

noncomputable section
namespace Coulomb
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

open MeasureTheory
open scoped RealInnerProductSpace

def total (w : ι → ι → ℝ) (z : ι → E) := ∑ i, ∑ j, ‖z i - z j‖ * w i j
def proj (z : ι → E) (u : E) (i : ι) := ⟪u,z i⟫

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem scont (w : ι → ι → ℝ) (z : ι → E) :
    Continuous (fun u => score w (proj z u)) := by
  unfold score proj
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_id.inner continuous_const).sub
      (continuous_id.inner continuous_const)).abs).mul continuous_const

theorem avg_total (w : ι → ι → ℝ) (z : ι → E) {v : E} (hv : ‖v‖ = 1) (R : ℝ) :
    (∫ u, window R u * score w (proj z u)) = total w z * avg R v := by
  let f : ι → ι → E → ℝ := fun i j u => (window R u * |⟪u, z i - z j⟫|) * w i j
  have hai (i j : ι) : Integrable (f i j) volume := by
    apply Integrable.mul_const
    exact ((win_cont R).mul ((continuous_id.inner continuous_const).abs)
      ).integrable_of_hasCompactSupport (win_supp R).mul_right
  have feq (u : E) : window R u * score w (proj z u) = ∑ i, ∑ j, f i j u := by
    simp only [score, proj, f, Finset.mul_sum, inner_sub_right, mul_assoc]
  simp_rw [feq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hai i j]
  simp only [total, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hai i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [f]
  rw [integral_mul_const]
  change avg R (z i - z j) * w i j = _
  rw [avg_norm R hv (z i - z j)]
  ring

variable [DecidableEq ι] [Nontrivial E]

theorem unit_vector (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] : ∃ v : F, ‖v‖ = 1 := by
  obtain ⟨a,ha⟩ := exists_ne (0 : F)
  refine ⟨‖a‖⁻¹ • a, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]


theorem total_le {w : ι → ι → ℝ} (hs : ∀ i j, w i j = w j i) (hw : Valid w)
    (z : ι → E) : total w z ≤ 0 := by
  obtain ⟨v,hv⟩ := unit_vector E
  apply nonpos_of_mul_nonpos_left _ (avg_pos hv (show (1:ℝ) < 2 by norm_num))
  rw [← avg_total _ _ hv]
  exact integral_nonpos fun u => mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
    (score_nonpos hs hw _)

theorem proj_tight {w : ι → ι → ℝ} (hs : ∀ i j, w i j = w j i) (hw : Valid w)
    {z : ι → E} (hz : total w z = 0) (u : E) : score w (proj z u) = 0 := by
  obtain ⟨v,hv⟩ := unit_vector E
  let R := ‖u‖ + 1
  have hu : window R u ≠ 0 := by simp [window, R]
  by_contra he
  have hp := Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := volume) (x := u) ((win_cont R).mul (scont w z).neg) (win_supp R).mul_right
    (fun a => mul_nonneg (le_max_right _ _) (neg_nonneg.mpr (score_nonpos hs hw _)))
    (mul_ne_zero hu (neg_ne_zero.mpr he))
  change 0 < ∫ x, window R x * -score w (proj z x) at hp
  simp only [mul_neg, integral_neg, avg_total w z hv, hz, zero_mul, neg_zero, lt_self_iff_false] at hp
end Coulomb
