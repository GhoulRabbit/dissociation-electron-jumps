import Coulomb.OctetCells

noncomputable section
namespace Coulomb.Octet
open Filter Topology

variable (P : Price)

/-- Input from the variational calculation. R is the unscaled excess
above the atomic energy. A single comparison vector per set of sites
suffices. The allocation in the lower bound can vary with t and k. -/
structure CellEstimates (R : ℕ → Spectrum) (D : ℝ) : Prop where
  trial : ∀ S : Config, ∀ᶠ t in atTop, R t (count S) ≤ ordinary P t (lift S) D
  localize : ∀ k : ℤ, 0 ≤ k → k ≤ 8 → ∀ᶠ t in atTop,
    ∃ C : Charge, (C.card : ℤ) = k ∧
      (simple C → ordinary P t C (-D) ≤ R t k) ∧
      (¬ simple C → crowded P t D ≤ R t k)

def amplify (R : ℕ → Spectrum) (t : ℕ) (k : ℤ) := factor t * R t k

theorem factor_nonneg (t : ℕ) : 0 ≤ factor t := by unfold factor; positivity

variable {P} {R : ℕ → Spectrum} {D : ℝ}

theorem CellEstimates.above (H : CellEstimates P R D) {k : ℤ} (hk : 0 ≤ k) (hm : k ≤ 7)
    {x : ℝ} (hu : spectrumOf count (potential P.val) k < x) :
    ∀ᶠ t in atTop, amplify R t k < x := by
  obtain ⟨S,hs,eq,_⟩ := sector_value count (potential P.val) k (realizes k hk hm)
  rw [eq,← lift_sites S] at hu
  filter_upwards [H.trial S,
    (ordinary_limit P (lift_simple S) D).eventually (gt_mem_nhds hu)] with t ht hu'
  rw [hs] at ht
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (factor_nonneg t)) hu'

theorem CellEstimates.below (H : CellEstimates P R D) {k : ℤ} (hk : 0 ≤ k) (hm : k ≤ 7)
    {x : ℝ} (hl : x < spectrumOf count (potential P.val) k) :
    ∀ᶠ t in atTop, x < amplify R t k := by
  obtain ⟨S,_,eq,opt⟩ := sector_value count (potential P.val) k (realizes k hk hm)
  rw [eq] at hl
  have low : ∀ᶠ t in atTop, ∀ C : Charge, (C.card : ℤ) = k → simple C →
      x < factor t * ordinary P t C (-D) := by
    apply eventually_all.mpr
    intro C
    by_cases h : (C.card : ℤ) = k ∧ simple C
    · have l := hl.trans_le (opt (sites C) ((project_count h.2).trans h.1))
      filter_upwards [(ordinary_limit P h.2 (-D)).eventually (lt_mem_nhds l)] with t ht
      exact fun _ _ => ht
    exact Eventually.of_forall fun _ a b => (h ⟨a,b⟩).elim
  filter_upwards [low,(crowded_limit P D).eventually (eventually_gt_atTop x),
    H.localize k hk (by omega)] with t h1 h2 h3
  obtain ⟨C,hc,hs,hd⟩ := h3
  by_cases h : simple C
  · exact (h1 C hc h).trans_le (mul_le_mul_of_nonneg_left (hs h) (factor_nonneg t))
  exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (hd h) (factor_nonneg t))

theorem CellEstimates.profile (H : CellEstimates P R D) :
    Profile (amplify R) (spectrumOf count (potential P.val)) 7 8 where
  tracks := by
    intro k hk hm
    exact tendsto_order.mpr ⟨fun _ => H.below hk hm,fun _ => H.above hk hm⟩
  high := by
    intro k hk hm
    apply tendsto_atTop_mono' atTop _ (crowded_limit P D)
    filter_upwards [H.localize k (by omega) hm] with t ht
    obtain ⟨C,hc,_,hd⟩ := ht
    have h : ¬ simple C := fun hs => by have h' := site_bound hs; omega
    exact mul_le_mul_of_nonneg_left (hd h) (factor_nonneg t)

end Coulomb.Octet
