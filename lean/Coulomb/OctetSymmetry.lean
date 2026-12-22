import Coulomb.OctetEnergy

noncomputable section
namespace Coulomb.Octet
open Finset

theorem one_shape {S : Config} (h : S ∈ groupOne) :
    count S = 4 ∧ 0 ∈ S := by
  revert h
  exact (show ∀ T : Config, T ∈ groupOne → count T = 4 ∧ 0 ∈ T by decide +kernel) S

theorem two_shape {S : Config} (h : S ∈ groupTwo) :
    count S = 4 ∧ 0 ∉ S := by
  revert h
  exact (show ∀ T : Config, T ∈ groupTwo → count T = 4 ∧ 0 ∉ T by decide +kernel) S

set_option maxHeartbeats 1600000 in
theorem one_equal {S : Config} (h : S ∈ groupOne) : energy S = energy withSite := by
  simp only [groupOne,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · rfl
  all_goals
    simp [energy,withSite,sum_insert,edge,normSq,coord,Site]
  all_goals norm_num

set_option maxHeartbeats 1600000 in
theorem two_equal {S : Config} (h : S ∈ groupTwo) : energy S = energy withoutSite := by
  simp only [groupTwo,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · rfl
  all_goals
    simp [energy,withoutSite,sum_insert,edge,normSq,coord,Site]
  all_goals norm_num
  rw [show (1452:ℝ) = 3 * 22^2 by norm_num,Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

end Coulomb.Octet
