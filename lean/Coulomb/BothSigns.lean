import Coulomb.Responses
import Coulomb.LiftFace

noncomputable section
namespace Coulomb
open Filter Topology

variable {V : ℕ → Spectrum} {a : ℕ → ℝ} {f : Spectrum} {m M l u : ℤ} {b e d p : ℝ}

theorem vacancy_units (t : ℕ) (ha : 0 < a t) (k : ℤ) :
    tilt (ion V a M b e t) p k =
    a t * (tilt (V t) (e-p/a t) (M-k) - (b-(e-p/a t)*M)) := by
  unfold tilt ion
  push_cast
  field_simp
  ring

theorem hydride_units (t : ℕ) (ha : 0 < a t) (k : ℤ) :
    tilt (anion V a M b d t) p k =
    a t * (tilt (V t) (d+p/a t) (M+k) - (b-(d+p/a t)*M)) := by
  unfold tilt anion
  push_cast
  field_simp
  ring

theorem simultaneous (D : Face f m l u p) (H : Responses V a f m M b e d) :
    ∀ᶠ t in atTop, ∃ μ ν : ℝ, μ < ν ∧ ν < 0 ∧
      ExactPair (V t) μ (M-u) (M-l) ∧ ExactPair (V t) ν (M+l) (M+u) := by
  let μ t := e - chord (ion V a M b e t) l u / a t
  let ν t := d + chord (anion V a M b d t) l u / a t
  have hμ : Tendsto μ atTop (𝓝 e) := by
    simpa [μ] using (shift_small D H.vacancies H.grows).const_sub e
  have hν : Tendsto ν atTop (𝓝 d) := by
    simpa [ν] using (shift_small D H.hydrides H.grows).const_add d
  have hu := D.right.trans H.room
  have hl := D.left
  have ht := D.wider
  filter_upwards [D.exposed H.vacancies H.ion_out,D.exposed H.hydrides H.anion_out,
    hμ.eventually_lt hν H.slopes, hν.eventually (gt_mem_nhds H.bound),
    H.grows.eventually (eventually_gt_atTop 0), H.saturation] with t neg pos lt h0 he hf
  refine ⟨μ t,ν t,lt,h0,?_,?_⟩
  · have h : ExactPair (V t) (μ t) (M-l) (M-u) :=
      flat_lift (fun k => M-k) neg (by omega) (by dsimp only; omega) (by dsimp only; omega)
        (fun j h1 h2 => ⟨M-j,by omega,by omega,by dsimp only; omega⟩)
        (lt.trans h0) he hf (vacancy_units t he)
    intro j hj
    exact (h j hj).trans or_comm
  exact flat_lift (fun k => M+k) pos (by omega) (by dsimp only; omega) (by dsimp only; omega)
    (fun j h1 h2 => ⟨j-M,by omega,by omega,by dsimp only; omega⟩)
    h0 he hf (hydride_units t he)

theorem both_bound {X : Type*} {T : System X} {x : ℕ → X}
    (D : Face f m l u p) (H : Responses (T.energy ∘ x) a f m M b e d)
    (A : Dissociation T M e d) (size : ∀ t, T.size (x t) = M)
    (sep : Tendsto (T.sep ∘ x) atTop atTop) :
    ∀ᶠ t in atTop,
      (∀ n : ℤ, 1 ≤ n → (Binds T (x t) n ↔ n ≤ 2*M)) ∧
      ∃ μ ν : ℝ, μ < ν ∧ ν < 0 ∧
        ExactPair (T.energy (x t)) μ (M-u) (M-l) ∧
        ExactPair (T.energy (x t)) ν (M+l) (M+u) := by
  obtain ⟨r,hr⟩ := (binding A).exists
  filter_upwards [simultaneous D H,sep.eventually (eventually_gt_atTop (r:ℝ))] with t h ht
  exact ⟨hr _ (size t) ht,h⟩
end Coulomb
