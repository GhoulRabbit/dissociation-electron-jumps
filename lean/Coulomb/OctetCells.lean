import Coulomb.OctetCharge

noncomputable section
namespace Coulomb.Octet
open Filter Topology

variable (P : Price)

def intra (t : ℕ) := dist (position P t none) (position P t (some 0))

def response (t : ℕ) (C : Charge) : ℝ :=
  if 0 ∈ sites C then 9 / (4 * intra P t ^ 4) else 0

/-- Unscaled energy of a cell with at most one charge per site,
including a signed allowance for the fifth-order error. -/
def ordinary (t : ℕ) (C : Charge) (D : ℝ) :=
  cross P t C - response P t C + D / (t:ℝ)^5

def crowded (t : ℕ) (D : ℝ) := (intra P t)⁻¹ - D / (t:ℝ)^4

theorem response_exact (t : ℕ) (ht : 0 < t) (C : Charge) :
    factor t * response P t C = if 0 ∈ sites C then P.val else 0 := by
  unfold response
  split
  · exact polarization P t ht
  rw [mul_zero]

theorem error_limit (D : ℝ) :
    Tendsto (fun t : ℕ => factor t * (D / (t:ℝ)^5)) atTop (𝓝 0) := by
  have h := time_top.inv_tendsto_atTop.const_mul D
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  change D * (t:ℝ)⁻¹ = _
  unfold factor
  have hp : (t:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem ordinary_limit {C : Charge} (hs : simple C) (D : ℝ) :
    Tendsto (fun t => factor t * ordinary P t C D) atTop
      (𝓝 (potential P.val (sites C))) := by
  rw [potential_of_simple P hs]
  have h := ((cross_limit P C).sub_const (if 0 ∈ sites C then P.val else 0)).add
    (error_limit D)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [ordinary,mul_add,mul_sub,response_exact P t ht]

theorem crowded_limit (D : ℝ) :
    Tendsto (fun t => factor t * crowded P t D) atTop atTop := by
  have h := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp time_top
  have q := Tendsto.atTop_mul_const (inv_pos.mpr (radius_pos P)) h
  apply (tendsto_atTop_add_const_right atTop (-D) q).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  change (t:ℝ)^3 * (radius P)⁻¹ + -D = _
  rw [crowded,intra,pair_distance]
  have hp : (t:ℝ) ≠ 0 := by positivity
  have hr := (radius_pos P).ne'
  unfold factor
  field_simp
  ring

end Coulomb.Octet
