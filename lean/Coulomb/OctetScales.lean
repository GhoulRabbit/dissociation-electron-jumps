import Coulomb.OctetAttainment

noncomputable section
namespace Coulomb.Octet
open Filter Topology

variable (P : Price)

theorem intersite_ratio {a b : Nucleus} (h : siteOf a ≠ siteOf b) :
    Tendsto (fun t : ℕ => dist (position P t a) (position P t b) / t) atTop atTop := by
  have hp := dist_pos.mpr (distinct.ne h)
  have hc := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp time_top
  apply (Tendsto.atTop_mul_pos hp hc
    ((normalized_limit P a).dist (normalized_limit P b))).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hp' : (t:ℝ) ≠ 0 := by positivity
  change (t:ℝ)^3 * _ = _
  rw [scaled_distance P t ht]
  unfold factor
  field_simp
  ring

def Nearest (Y : Nucleus → Space) (r : ℝ) :=
  (∀ a b, a ≠ b → r ≤ dist (Y a) (Y b)) ∧
    ∃ a b, a ≠ b ∧ dist (Y a) (Y b) = r

theorem nearest : ∀ᶠ t in atTop, Nearest (position P t) (intra P t) := by
  have m : ∀ᶠ t in atTop, ∀ a b, a ≠ b → intra P t ≤ dist (position P t a) (position P t b) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases h : siteOf a = siteOf b
    · apply Eventually.of_forall
      intro t g
      rcases covered g h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact le_rfl
      rw [dist_comm]
      exact le_rfl
    filter_upwards [(intersite_ratio P h).eventually (eventually_ge_atTop (radius P)),
      eventually_gt_atTop 0] with t ht hp
    intro _
    rw [intra,pair_distance,mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < t)).mp ht
  filter_upwards [m] with t ht
  exact ⟨ht,none,some 0,by decide,rfl⟩

theorem end_points : dist (point 0) (point 6) = 26/5 := by
  have h := square_distance 0 6
  rw [show normSq 0 6 = 10816 by decide] at h
  norm_num at h
  nlinarith only [h,dist_nonneg (x := point 0) (y := point 6)]

theorem span : ∀ᶠ t in atTop,
    (519 / 100) * factor t < dist (position P t none) (position P t (some 6)) := by
  have h := (normalized_limit P none).dist (normalized_limit P (some 6))
  simp only [siteOf,end_points] at h
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (519:ℝ)/100 < 26/5)),
    eventually_gt_atTop 0] with t ht hp
  rw [scaled_distance P t hp,mul_comm (519/100:ℝ)]
  exact mul_lt_mul_of_pos_left ht (show 0 < factor t by unfold factor; positivity)

end Coulomb.Octet
