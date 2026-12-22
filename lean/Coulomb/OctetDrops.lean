import Coulomb.OctetOptimal

noncomputable section
namespace Coulomb.Octet
open Filter Topology

def dropAt (E : Spectrum) (k : ℤ) := 2 * E k - E (k-1) - E (k+1)

theorem scaled {R : ℕ → Spectrum} {v : ℝ} (H : Profile R (profile v) 7 8) :
    Tendsto (fun t => 2*R t 4 - R t 3 - R t 5) atTop (𝓝 (defect v)) := by
  have hl := H.tracks 3 (by decide) (by decide)
  have hm := H.tracks 4 (by decide) (by decide)
  have hu := H.tracks 5 (by decide) (by decide)
  exact ((hm.const_mul (2:ℝ)).sub hl).sub hu

variable {V : ℕ → Spectrum} {a : ℕ → ℝ} {b e d v : ℝ}

theorem both_limits (H : Responses V a (profile v) 7 8 b e d) :
    Tendsto (fun t => a t * dropAt (V t) 4) atTop (𝓝 (defect v)) ∧
    Tendsto (fun t => a t * dropAt (V t) 12) atTop (𝓝 (defect v)) := by
  constructor
  · apply (scaled H.vacancies).congr'
    apply Eventually.of_forall
    intro t
    norm_num [ion,dropAt]
    ring
  apply (scaled H.hydrides).congr'
  apply Eventually.of_forall
  intro t
  norm_num [anion,dropAt]
  ring

theorem both_drops (H : Responses V a (profile v) 7 8 b e d) (w : Window v)
    {q : ℝ} (hq : q < defect v) :
    ∀ᶠ t in atTop, q < a t * dropAt (V t) 4 ∧
      q < a t * dropAt (V t) 12 ∧
      ∃ μ ν : ℝ, μ < ν ∧ ν < 0 ∧
        ExactPair (V t) μ 3 5 ∧ ExactPair (V t) ν 11 13 := by
  obtain ⟨l,r⟩ := both_limits H
  exact (l.eventually (lt_mem_nhds hq)).and
    ((r.eventually (lt_mem_nhds hq)).and (simultaneous (exposed_pair w) H))

end Coulomb.Octet
