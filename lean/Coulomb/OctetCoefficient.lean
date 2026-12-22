import Coulomb.OctetOptimal

noncomputable section
namespace Coulomb.Octet

theorem lo_pos : 0 < lo := by linarith only [endpoints.1.1]
theorem best_pos : 0 < best := lo_pos.trans admissible.2.1
theorem best_defect : 0 < defect best := (defect_iff _).mpr admissible.2
theorem best_value : defect best = (hi - lo)/2 := by
  rw [defect_formula ⟨admissible.2.1.le,admissible.2.2.le⟩,tent_best]

/-- With the nearest separation as the unit of length, the same price
remains the unique optimum. -/
theorem relative_optimal {v : ℝ} (hv : 0 < v) (h : v ≠ best) :
    defect v / v < defect best / best := by
  rw [div_lt_div_iff₀ hv best_pos]
  rcases lt_or_gt_of_ne h with lt|gt
  · by_cases w : Window v
    · rw [defect_formula ⟨w.1.le,w.2.le⟩,best_value]
      have l : tent v ≤ v-lo := min_le_left _ _
      have y := mul_pos (sub_pos.mpr lt) lo_pos
      have eq := congrArg (fun u => u*v) midpoint
      dsimp only at eq
      linarith only [eq,y,mul_le_mul_of_nonneg_right l best_pos.le]
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_gt (mt (defect_iff _).mp w)) best_pos.le) (mul_pos best_defect hv)
  exact (mul_lt_mul_of_pos_right (optimal h) best_pos).trans (mul_lt_mul_of_pos_left gt best_defect)

theorem reference_range :
    0.0057978006 < defect (2/5) ∧ defect (2/5) < 0.0057978007 := by
  rw [defect_formula ⟨admissible.1.1.le,admissible.1.2.le⟩,tent_old]
  constructor <;> linarith only [endpoints.2.1]

theorem optimum_range :
    0.0116348701 < defect best ∧ defect best < 0.0116348703 := by
  rw [best_value]
  constructor <;> linarith only [endpoints.1,endpoints.2.1]

end Coulomb.Octet
