import Coulomb.OctetBounds
import Coulomb.OctetCoefficient

noncomputable section
namespace Coulomb.Octet
open Filter Topology

variable (P : Price)

abbrev Law := (Nucleus → Space) → Spectrum

def vacant (E : Law) (e : ℝ) (t : ℕ) (k : ℤ) :=
  E (position P t) (8-k) - 8*e + e*k

def added (E : Law) (e d : ℝ) (t : ℕ) (k : ℤ) :=
  E (position P t) (8+k) - 8*e - d*k

/-- The spectral inputs retained from the paper. The two error constants
need not agree. No convergence, price gap or minimizing pair is assumed. -/
structure Spectral (E : Law) (e d : ℝ) : Prop where
  slopes : e < d
  bound : d < 0
  removal : ∃ D, CellEstimates P (vacant P E e) D
  addition : ∃ D, CellEstimates P (added P E e d) D
  tail : ∀ᶠ t in atTop, ∀ n : ℤ, 16 < n → E (position P t) n = E (position P t) 16

variable {P} {E : Law} {e d : ℝ}

theorem Spectral.limits (H : Spectral P E e d) :
    Responses (fun t => E (position P t)) factor
      (profile P.val) 7 8 (8*e) e d where
  room := by decide
  slopes := H.slopes
  bound := H.bound
  grows := factor_top
  vacancies := H.removal.choose_spec.profile
  hydrides := H.addition.choose_spec.profile
  saturation := H.tail

def difference (U : Spectrum) (n : ℤ) := U (n-1) + U (n+1) - 2 * U n

theorem difference_bound {t : ℕ} {U : Spectrum} {n : ℤ} {q : ℝ}
    (ht : 0 < t) (h : q < factor t * dropAt U n) :
    difference U n < -(q / (t:ℝ)^4) := by
  have hp : 0 < factor t := by unfold factor; positivity
  have eq : difference U n = -dropAt U n := by unfold difference dropAt; ring
  rw [eq,neg_lt_neg_iff]
  change q / factor t < _
  rw [div_lt_iff₀ (by positivity)]
  linarith only [h]

/-- The eight-proton half of Theorem 1.4, conditional on the atomic and
localization estimates. The same configuration works for both signs. -/
theorem attainment (H : Spectral P E e d) (w : Window P.val) (L : ℝ) :
    ∃ Y : Nucleus → Space, Function.Injective Y ∧ Separated Y L ∧
      difference (E Y) 4 < 0 ∧ difference (E Y) 12 < 0 ∧
      ∃ μ ν : ℝ, μ < ν ∧ ν < 0 ∧
        ExactPair (E Y) μ 3 5 ∧ ExactPair (E Y) ν 11 13 := by
  let q := defect P.val / 2
  have hx := (defect_iff _).mpr w
  have hp : 0 < q := by unfold q; positivity
  have hq : q < defect P.val := by unfold q; linarith
  obtain ⟨t,hs,ht,h4,h12,ties⟩ := ((separated P (max 0 L)).and
    ((eventually_gt_atTop 0).and (both_drops H.limits w hq))).exists
  have neg : -(q / (t:ℝ)^4) < 0 := by
    exact neg_lt_zero.mpr (by positivity)
  refine ⟨position P t,?_,fun a b h => (le_max_right _ _).trans_lt (hs a b h),
    (difference_bound ht h4).trans neg,(difference_bound ht h12).trans neg,ties⟩
  intro a b eq
  by_contra h
  exact dist_pos.mp ((le_max_left _ _).trans_lt (hs a b h)) eq

end Coulomb.Octet
