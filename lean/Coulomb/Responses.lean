import Coulomb.SectorLimit

noncomputable section
namespace Coulomb
open Filter Topology

def ion (V : ℕ → Spectrum) (a : ℕ → ℝ) (M : ℤ) (b e : ℝ) (t : ℕ) (k : ℤ) : ℝ :=
  a t * (V t (M-k) - b + e*k)

def anion (V : ℕ → Spectrum) (a : ℕ → ℝ) (M : ℤ) (b d : ℝ) (t : ℕ) (k : ℤ) : ℝ :=
  a t * (V t (M+k) - b - d*k)

/-- The two signed expansions have the same classical limiting spectrum.
The coefficient a is the inverse interaction scale (t^4 in the application). -/
structure Responses (V : ℕ → Spectrum) (a : ℕ → ℝ) (f : Spectrum)
    (m M : ℤ) (b e d : ℝ) : Prop where
  room : m ≤ M
  slopes : e < d
  bound : d < 0
  grows : Tendsto a atTop atTop
  vacancies : Profile (ion V a M b e) f m M
  hydrides : Profile (anion V a M b d) f m M
  saturation : ∀ᶠ t in atTop, ∀ n : ℤ, 2*M < n → V t n = V t (2*M)

variable {V R : ℕ → Spectrum} {a : ℕ → ℝ} {f : Spectrum} {m M l u : ℤ} {b e d p : ℝ}

theorem Profile.lower (H : Profile R f m M) (k : ℤ) (hk : 0 ≤ k) (hm : k ≤ M) :
    ∀ᶠ t in atTop, f k - 1 ≤ R t k := by
  rcases le_or_gt k m with h|h
  · exact ((H.tracks k hk h).eventually
      (lt_mem_nhds (show f k - 1 < f k by linarith))).mono fun _ z => le_of_lt z
  exact (H.high k h hm).eventually (eventually_ge_atTop _)

theorem wrong_branch (H : Profile R f m M) {r : ℕ → ℝ} {k : ℤ} {w : ℝ}
    (hk : 0 ≤ k) (hm : k ≤ M) (hw : 0 < w) (ha : Tendsto a atTop atTop)
    (h : ∀ t, r t = R t k + a t*w) : Tendsto r atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [H.lower k hk hm,
    ha.eventually (eventually_ge_atTop ((x-(f k-1))/w))] with t ht hh
  rw [h]
  linarith [(div_le_iff₀ hw).mp hh]

theorem Responses.ion_out (H : Responses V a f m M b e d)
    (k : ℤ) (hk : -M ≤ k) (hn : k < 0) :
    Tendsto (fun t => ion V a M b e t k) atTop atTop := by
  have neg : 0 < -(k:ℝ) := neg_pos.mpr (by exact_mod_cast hn)
  apply wrong_branch H.hydrides (k := -k) (by omega) (by omega)
    (mul_pos (sub_pos.mpr H.slopes) neg) H.grows
  intro t
  unfold ion anion
  rw [← sub_eq_add_neg]
  push_cast
  ring

theorem Responses.anion_out (H : Responses V a f m M b e d)
    (k : ℤ) (hk : -M ≤ k) (hn : k < 0) :
    Tendsto (fun t => anion V a M b d t k) atTop atTop := by
  have neg : 0 < -(k:ℝ) := neg_pos.mpr (by exact_mod_cast hn)
  apply wrong_branch H.vacancies (k := -k) (by omega) (by omega)
    (mul_pos (sub_pos.mpr H.slopes) neg) H.grows
  intro t
  unfold ion anion
  rw [sub_neg_eq_add]
  push_cast
  ring

theorem shift_small (D : Face f m l u p) (H : Profile R f m M)
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun t => chord (R t) l u / a t) atTop (𝓝 0) :=
  (D.price_limit H).div_atTop ha
end Coulomb
