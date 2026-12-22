import Coulomb.ScaledGap

noncomputable section
namespace Coulomb
open Filter Finset Topology

/-- A strict two-point face of the finite classical spectrum. -/
structure Face (f : Spectrum) (m l u : ℤ) (p : ℝ) : Prop where
  left : 0 ≤ l
  wider : l < u
  right : u ≤ m
  tie : tilt f p l = tilt f p u
  strict : ∀ k, 0 ≤ k → k ≤ m → k ≠ l → k ≠ u → tilt f p l < tilt f p k

/-- Convergence at every allowed magnitude, and divergence outside.
Here t indexes the separating geometries, not the sites. -/
structure Profile (R : ℕ → Spectrum) (f : Spectrum) (m M : ℤ) : Prop where
  tracks : ∀ k, 0 ≤ k → k ≤ m → Tendsto (fun t => R t k) atTop (𝓝 (f k))
  high : ∀ k, m < k → k ≤ M → Tendsto (fun t => R t k) atTop atTop

def Exposes (r : Spectrum) (M l u : ℤ) (p : ℝ) : Prop :=
  tilt r p l = tilt r p u ∧ ∀ k, -M ≤ k → k ≤ M → k ≠ l → k ≠ u →
    tilt r p l < tilt r p k

variable {R : ℕ → Spectrum} {f : Spectrum} {m M l u k : ℤ} {p : ℝ}

theorem Face.slope (D : Face f m l u p) : chord f l u = p := by
  have h : (0:ℝ) < u-(l:ℝ) := sub_pos.mpr (by exact_mod_cast D.wider)
  have q := D.tie
  unfold tilt at q
  exact (div_eq_iff h.ne').mpr (by linarith)

theorem Face.price_limit (D : Face f m l u p) (H : Profile R f m M) :
    Tendsto (fun t => chord (R t) l u) atTop (𝓝 p) := by
  rw [← D.slope]
  exact ((H.tracks u (by linarith [D.left,D.wider]) D.right).sub
    (H.tracks l D.left (D.wider.le.trans D.right))).div_const _

theorem Face.chord_competitor (D : Face f m l u p) (H : Profile R f m M)
    (hn : ∀ j, -M ≤ j → j < 0 → Tendsto (fun t => R t j) atTop atTop)
    (hl : -M ≤ k) (hu : k ≤ M) (hl' : k ≠ l) (hu' : k ≠ u) :
    ∀ᶠ t in atTop, tilt (R t) (chord (R t) l u) l < tilt (R t) (chord (R t) l u) k := by
  have cl := D.price_limit H
  have lo : Tendsto (fun t => tilt (R t) (chord (R t) l u) l) atTop (𝓝 (tilt f p l)) :=
    (H.tracks l D.left (D.wider.le.trans D.right)).sub (cl.mul_const _)
  by_cases h : 0 ≤ k ∧ k ≤ m
  · have hi : Tendsto (fun t => tilt (R t) (chord (R t) l u) k) atTop (𝓝 (tilt f p k)) :=
      (H.tracks k h.1 h.2).sub (cl.mul_const _)
    exact lo.eventually_lt hi (D.strict k h.1 h.2 hl' hu')
  have high : Tendsto (fun t => R t k) atTop atTop := by
    rcases lt_or_ge k 0 with hk|hk
    · exact hn k hl hk
    exact H.high k (by omega) hu
  have up := lo.add (cl.mul_const (k:ℝ))
  filter_upwards [up.eventually (gt_mem_nhds (lt_add_one _)),
    high.eventually (eventually_ge_atTop (tilt f p l + p*k + 1))] with t h1 h2
  exact lt_sub_iff_add_lt.mpr (lt_of_lt_of_le h1 h2)

theorem Face.exposed (D : Face f m l u p) (H : Profile R f m M)
    (hn : ∀ j, -M ≤ j → j < 0 → Tendsto (fun t => R t j) atTop atTop) :
    ∀ᶠ t in atTop, Exposes (R t) M l u (chord (R t) l u) := by
  have h : ∀ᶠ t in atTop, ∀ k ∈ Icc (-M) M, k ≠ l → k ≠ u →
      tilt (R t) (chord (R t) l u) l < tilt (R t) (chord (R t) l u) k := by
    apply (eventually_all_finset _).mpr
    intro j hj
    by_cases x : j = l ∨ j = u
    · exact Eventually.of_forall (by intro _ a b; tauto)
    push_neg at x
    exact (D.chord_competitor H hn (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 x.1 x.2).mono
      (fun _ a _ _ => a)
  filter_upwards [h] with t ht
  exact ⟨secant_tie D.wider, fun j a b => ht j (mem_Icc.mpr ⟨a,b⟩)⟩
end Coulomb
