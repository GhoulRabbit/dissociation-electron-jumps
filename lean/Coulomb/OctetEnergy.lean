import Coulomb.OctetData

noncomputable section
namespace Coulomb.Octet
open Finset

/-- Each unordered pair is counted in increasing order. -/
def edge (i j : Site) : ℝ :=
  if i < j then 20 / Real.sqrt (normSq i j : ℝ) else 0

def energy (S : Config) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, edge i j)

def allowance (i j : Site) : ℤ := if i < j then 1 else 0

def budget (S : Config) : ℤ := ∑ i ∈ S, ∑ j ∈ S, allowance i j

theorem budget_tied : budget left = 3 ∧ budget right = 10 ∧
    budget withSite = 6 ∧ budget withoutSite = 6 := by decide +kernel

theorem bracket (i j : Site) :
    (weight i j : ℝ) ≤ 1000000000000 * edge i j ∧
    1000000000000 * edge i j ≤ (weight i j : ℝ) + allowance i j := by
  by_cases h : i < j
  · obtain ⟨hp,hw,hl,hu⟩ := (per_edge i j).1 h
    have hp' : (0 : ℝ) < normSq i j := by exact_mod_cast hp
    have hw' : (0 : ℝ) ≤ weight i j := by exact_mod_cast hw
    have hl' : (weight i j : ℝ)^2 * normSq i j ≤ 20000000000000^2 := by exact_mod_cast hl
    have hu' : (20000000000000 : ℝ)^2 < ((weight i j : ℝ) + 1)^2 * normSq i j := by exact_mod_cast hu
    have hr := Real.sqrt_pos.mpr hp'
    have hs := Real.sq_sqrt hp'.le
    simp only [edge,allowance,ite_eq_left h,Int.cast_one,← mul_div_assoc,show (1000000000000 : ℝ) * 20 = 20000000000000 by norm_num]
    constructor
    · apply (le_div_iff₀ hr).mpr
      apply (sq_le_sq₀ (mul_nonneg hw' hr.le) (by norm_num)).mp
      rw [mul_pow,hs]
      exact hl'
    · apply (div_le_iff₀ hr).mpr
      apply (sq_le_sq₀ (by norm_num) (mul_nonneg (by linarith only [hw']) hr.le)).mp
      rw [mul_pow,hs]
      exact hu'.le
  · simp [edge,h,allowance,(per_edge i j).2 h]

theorem enclose (S : Config) :
    (score S : ℝ) ≤ 1000000000000 * energy S ∧
    1000000000000 * energy S ≤ (score S : ℝ) + budget S := by
  have lo := sum_le_sum (s := S) fun i _ =>
    sum_le_sum (s := S) fun j _ => (bracket i j).1
  have hi := sum_le_sum (s := S) fun i _ =>
    sum_le_sum (s := S) fun j _ => (bracket i j).2
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at lo hi
  unfold score energy budget
  push_cast
  exact ⟨lo,hi⟩

end Coulomb.Octet
