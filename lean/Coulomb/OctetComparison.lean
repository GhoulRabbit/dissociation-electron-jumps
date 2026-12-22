import Coulomb.OctetMargins

noncomputable section
namespace Coulomb.Octet
open Filter Topology

theorem radius_change :
    1.0036 * radius original < radius design ∧
      radius design < 1.0037 * radius original := by
  have h := radius_four original
  norm_num [original] at h
  change radius original ^ 4 = 45/8 at h
  have k : radius design ^ 4 = 9 / (4*best) := radius_four design
  have p : (0:ℝ) < 4*best := mul_pos (by norm_num) best_pos
  have po := radius_pos original
  have pd := radius_pos design
  have a : (1.0036 * radius original) ^ 4 < radius design ^ 4 := by
    rw [mul_pow,k,h,lt_div_iff₀ p]
    linarith only [endpoints.2.2.2]
  have b : radius design ^ 4 < (1.0037 * radius original) ^ 4 := by
    rw [mul_pow,k,h,div_lt_iff₀ p]
    linarith only [endpoints.2.2.1]
  constructor
  · exact lt_of_not_ge (fun y => not_le.mpr a (pow_le_pow_left₀ pd.le y _))
  exact lt_of_not_ge (fun y => not_le.mpr b (pow_le_pow_left₀ (by positivity) y _))

theorem beats_twice {f g : ℕ → ℝ}
    (a : Tendsto (fun t => factor t * f t) atTop (𝓝 (defect (2/5))))
    (b : Tendsto (fun t => factor t * g t) atTop (𝓝 (defect best))) :
    ∀ᶠ t in atTop, 0 < f t ∧ 2 * f t < g t := by
  have u := (defect_iff _).mpr admissible.1
  have l := a.eventually (lt_mem_nhds u)
  have r := (b.sub (a.const_mul 2)).eventually (lt_mem_nhds (sub_pos.mpr doubled))
  filter_upwards [l,r] with t h k
  constructor
  · apply lt_of_mul_lt_mul_left _ (factor_nonneg t)
    rwa [mul_zero]
  apply lt_of_mul_lt_mul_left _ (factor_nonneg t)
  rw [mul_left_comm]
  exact sub_pos.mp k

/-- Both defects more than double at the same outer scale. The price
change affects only the separation within the first pair. -/
theorem simultaneous_improvement {E : Law} {e d : ℝ}
    (H : Spectral original E e d) (K : Spectral design E e d) :
    ∀ᶠ t in atTop,
      (0 < dropAt (E (position original t)) 4 ∧
        2 * dropAt (E (position original t)) 4 < dropAt (E (position design t)) 4) ∧
      (0 < dropAt (E (position original t)) 12 ∧
        2 * dropAt (E (position original t)) 12 < dropAt (E (position design t)) 12) := by
  obtain ⟨a,b⟩ := both_limits H.limits
  obtain ⟨c,d'⟩ := both_limits K.limits
  exact (beats_twice a c).and (beats_twice b d')

end Coulomb.Octet
