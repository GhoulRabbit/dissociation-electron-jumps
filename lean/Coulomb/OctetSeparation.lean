import Coulomb.OctetNuclei

noncomputable section
namespace Coulomb.Octet
open Filter Topology

variable (P : Price)

theorem apart {a b : Nucleus} (h : siteOf a ≠ siteOf b) :
    Tendsto (fun t => dist (position P t a) (position P t b)) atTop atTop := by
  have hp := dist_pos.mpr (distinct.ne h)
  apply (Tendsto.atTop_mul_pos hp factor_top
    ((normalized_limit P a).dist (normalized_limit P b))).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (scaled_distance P _ ht _ _).symm

theorem covered {a b : Nucleus} (h : a ≠ b) (g : siteOf a = siteOf b) :
    (a = none ∧ b = some 0) ∨ (a = some 0 ∧ b = none) := by
  cases a <;> cases b <;> simp_all [siteOf,eq_comm]

theorem far {a b : Nucleus} (h : a ≠ b) :
    Tendsto (fun t => dist (position P t a) (position P t b)) atTop atTop := by
  by_cases g : siteOf a = siteOf b
  · have u := Tendsto.atTop_mul_const (radius_pos P) time_top
    rcases covered h g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [pair_distance] using u
    · simpa only [dist_comm (position P _ (some 0)) (position P _ none),pair_distance] using u
  exact apart P g

def Separated (Y : Nucleus → Space) (L : ℝ) :=
  ∀ a b, a ≠ b → L < dist (Y a) (Y b)

theorem separated (L : ℝ) :
    ∀ᶠ t in atTop, Separated (position P t) L := by
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  by_cases h : a = b
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  filter_upwards [(far P h).eventually (eventually_gt_atTop L)] with t ht
  exact fun _ => ht

theorem repulsion_limit {a b : Nucleus} (h : siteOf a ≠ siteOf b) :
    Tendsto (fun t => factor t * (dist (position P t a) (position P t b))⁻¹)
      atTop (𝓝 ((dist (point (siteOf a)) (point (siteOf b)))⁻¹)) := by
  apply (((normalized_limit P a).dist (normalized_limit P b)).inv₀
    (dist_ne_zero.mpr (distinct.ne h))).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hp : factor t ≠ 0 := by unfold factor; positivity
  rw [scaled_distance P t ht,mul_inv,mul_inv_cancel_left₀ hp]

theorem polarization (t : ℕ) (ht : 0 < t) :
    factor t * (9 / (4 * dist (position P t none) (position P t (some 0)) ^ 4)) = P.val := by
  have h : (t:ℝ) ≠ 0 := by positivity
  have hv := P.property.ne'
  rw [pair_distance,mul_pow,radius_four]
  unfold factor
  field_simp
  ring

end Coulomb.Octet
