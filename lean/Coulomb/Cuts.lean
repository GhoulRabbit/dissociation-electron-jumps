import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section
namespace Coulomb
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Finset

def cut (w : ι → ι → ℝ) (A : Finset ι) :=
  ∑ i, ∑ j, if i ∈ A ∧ j ∉ A then w i j else 0

def Valid (w : ι → ι → ℝ) : Prop := ∀ A, cut w A ≤ 0

def pre (r : ι → ℝ) (t : ℝ) := univ.filter fun i => r i < t

omit [DecidableEq ι] in
@[simp] theorem pre_mem (r : ι → ℝ) (t : ℝ) (i : ι) :
    i ∈ pre r t ↔ r i < t := by simp [pre]

def score (w : ι → ι → ℝ) (r : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, |r i - r j| * w i j

def crossTerm (w : ι → ι → ℝ) (r : ι → ℝ) (i j : ι) :=
  (Set.Ioc (r i) (r j)).indicator (fun _ => w i j)

theorem layer (w : ι → ι → ℝ) (r : ι → ℝ) (t : ℝ) :
    cut w (pre r t) = ∑ i, ∑ j, crossTerm w r i j t := by
  simp [cut, crossTerm, Set.indicator, Set.mem_Ioc]

omit [Fintype ι] [DecidableEq ι] in
theorem crossTerm_int (w : ι → ι → ℝ) (r : ι → ℝ) (i j : ι) :
    Integrable (crossTerm w r i j) volume := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  apply integrableOn_const.mpr
  right
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

theorem layer_int (w : ι → ι → ℝ) (r : ι → ℝ) :
    Integrable (fun t => cut w (pre r t)) volume := by
  simp only [layer]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => crossTerm_int w r i j

theorem area (w : ι → ι → ℝ) (r : ι → ℝ) :
    (∫ t, cut w (pre r t)) = ∑ i, ∑ j, max (r j - r i) 0 * w i j := by
  simp only [layer]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => crossTerm_int w r i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => crossTerm_int w r i j]
  refine sum_congr rfl fun j _ => ?_
  rw [crossTerm, integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc]
  rfl


theorem score_eq {w : ι → ι → ℝ} (hs : ∀ i j, w i j = w j i) (r : ι → ℝ) :
    score w r = 2 * ∫ t, cut w (pre r t) := by
  rw [area, two_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [score, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← hs i j, ← add_mul]
  rcases le_total (r i) (r j) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem score_nonpos {w : ι → ι → ℝ} (hs : ∀ i j, w i j = w j i) (hw : Valid w)
    (r : ι → ℝ) : score w r ≤ 0 := by
  rw [score_eq hs]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_nonpos fun t => hw _)


theorem prefixes_tight {w : ι → ι → ℝ} (hs : ∀ i j, w i j = w j i)
    (hw : Valid w) {r : ι → ℝ} (hz : score w r = 0) (t : ℝ) :
    cut w (pre r t) = 0 := by
  rw [score_eq hs] at hz
  have nn : 0 ≤ (fun u => -cut w (pre r u)) := fun u => neg_nonneg.mpr (hw _)
  have hz' : (∫ u, -cut w (pre r u)) = 0 := by rw [integral_neg]; linarith
  have hae := (integral_eq_zero_iff_of_nonneg nn (layer_int w r).neg).mp hz'
  by_cases hp : (pre r t).Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image (pre r t) r hp
    have ht := (pre_mem r t i).mp hi
    obtain ⟨u,hu,he⟩ : ∃ u ∈ Set.Ioc (r i) t, -cut w (pre r u) = 0 := by
      by_contra! hn
      have hsub : Set.Ioc (r i) t ⊆ {u | -cut w (pre r u) ≠ 0} := by
        exact fun u hu => hn u hu
      have h0 := measure_mono_null hsub (ae_iff.mp hae)
      rw [Real.volume_Ioc] at h0
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht))) h0
    have feq : pre r t = pre r u := by
      ext j
      simp only [pre_mem]
      exact ⟨fun hj => lt_of_le_of_lt (hm j ((pre_mem r t j).mpr hj)) hu.1,
        fun hj => lt_of_lt_of_le hj hu.2⟩
    rw [feq]
    exact neg_eq_zero.mp he
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp]
    simp [cut]
end Coulomb
