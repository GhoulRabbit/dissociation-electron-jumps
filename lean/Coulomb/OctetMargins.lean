import Coulomb.OctetScales

noncomputable section
namespace Coulomb.Octet
open Filter Topology

def design : Price := ⟨best,best_pos⟩
def original : Price := ⟨2/5,by norm_num⟩

def Margins (U : Spectrum) (Y : Nucleus → Space) (r : ℝ) (n : ℤ) : Prop :=
  difference U n < 0 ∧
  r^4 * difference U n < -(33/500) ∧
  Metric.diam (Set.range Y) * difference U n < -(3/50)

theorem restore_units {t : ℕ} {U : Spectrum} {n : ℤ} (ht : 0 < t)
    (hs : 519/100 * factor t < dist (position design t none) (position design t (some 6)))
    (h : 29/2500 < factor t * dropAt U n) :
    Margins U (position design t) (intra design t) n := by
  have neg := (difference_bound ht h).trans (neg_lt_zero.mpr (by positivity))
  have eq : difference U n = -dropAt U n := by unfold difference dropAt; ring
  have gap : factor t * difference U n < -(29/2500) := by rw [eq,mul_neg]; linarith
  refine ⟨neg,?_,?_⟩
  · have h4 : intra design t ^ 4 = factor t * (9 / (4 * best)) := by
      rw [intra,pair_distance,mul_pow,radius_four]; rfl
    rw [h4,mul_right_comm]
    have h1 : 0 < 9 / (4 * best) := div_pos (by norm_num) (mul_pos (by norm_num) best_pos)
    apply (mul_lt_mul_of_pos_right gap h1).trans
    rw [← mul_div_assoc,div_lt_iff₀ (mul_pos (by norm_num) best_pos)]
    linarith only [endpoints.2.2.2]
  have hd := hs.trans_le (Metric.dist_le_diam_of_mem
    (Set.finite_range (position design t)).isBounded (Set.mem_range_self _) (Set.mem_range_self _))
  exact (mul_lt_mul_of_neg_right hd neg).trans (by linarith only [gap])

/-- Quantitative attainment in terms of two intrinsic lengths of the
same eight-point configuration. -/
theorem quantitative {E : Law} {e d : ℝ} (H : Spectral design E e d) (L : ℝ) :
    ∃ (Y : Nucleus → Space) (r : ℝ), Function.Injective Y ∧
      L < r ∧ Nearest Y r ∧ Margins (E Y) Y r 4 ∧ Margins (E Y) Y r 12 ∧
      ∃ μ ν : ℝ, μ < ν ∧ ν < 0 ∧
        ExactPair (E Y) μ 3 5 ∧ ExactPair (E Y) ν 11 13 := by
  have w : Window design.val := admissible.2
  have q : (29:ℝ)/2500 < defect design.val := by
    change (29:ℝ)/2500 < defect best
    linarith only [optimum_range.1]
  obtain ⟨t,hs,ht,hn,hw,h4,h12,ties⟩ := ((separated design (max 0 L)).and
    ((eventually_gt_atTop 0).and ((nearest design).and ((span design).and 
      (both_drops H.limits w q))))).exists
  refine ⟨position design t,intra design t,?_,(le_max_right _ _).trans_lt (hs none (some 0) (by decide)),
    hn,restore_units ht hw h4,restore_units ht hw h12,ties⟩
  intro a b eq
  by_contra h
  exact dist_pos.mp ((le_max_left _ _).trans_lt (hs a b h)) eq

end Coulomb.Octet
