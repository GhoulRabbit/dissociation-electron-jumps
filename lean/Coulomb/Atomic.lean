import Coulomb.Descent
import Coulomb.CountStep
noncomputable section
namespace Coulomb
open Filter

def Half (μ : Series) (p : ℝ) (l : ℤ) : Prop :=
  (l = 0 ∧ ∀ᶠ t in atTop, μ t ≤ p) ∨ (l = 1 ∧ ∀ᶠ t in atTop, p ≤ μ t)

theorem half_sub {μ : Series} {p : ℝ} {l : ℤ} (h : Half μ p l)
    {φ : ℕ → ℕ} (hp : StrictMono φ) : Half (μ ∘ φ) p l := by
  rcases h with ⟨e,h⟩|⟨e,h⟩
  · exact Or.inl ⟨e,hp.tendsto_atTop.eventually h⟩
  exact Or.inr ⟨e,hp.tendsto_atTop.eventually h⟩

def Atomic (e : Energy) (p : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ t in atTop,
    e t 1 - e t 0 ≤ p - η ∧ p + η ≤ e t 2 - e t 1

theorem one_half {d μ : Series} {e : Energy} {l a : ℤ} {p : ℝ}
    (h : Half μ p l) (hd : ∀ᶠ t in atTop, 1 ≤ d t) (he : Atomic e p)
    (ha : Legal 1 a) (hn : Near d e μ 1 a) : 0 ≤ a-l*1 ∧ a-l*1 ≤ 1 := by
  unfold Legal at ha
  obtain ⟨η,hη,hu⟩ := he
  have k := hn 1 (by norm_num [Legal]) (η/2) (by positivity)
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · by_contra! hb
    have h2 : a = 2 := by omega
    subst a
    obtain ⟨t,ht,ht',he,hμ⟩ := (k.and (hd.and (hu.and h))).exists
    have hh : η ≤ grand e μ t 2 - grand e μ t 1 := by
      norm_num [grand]
      linarith [he.2]
    have hh' := mul_le_mul ht' hh hη.le (by linarith : 0 ≤ d t)
    linarith
  by_contra! hb
  have h0 : a = 0 := by omega
  subst a
  obtain ⟨t,ht,ht',he,hμ⟩ := (k.and (hd.and (hu.and h))).exists
  have hh : η ≤ grand e μ t 0 - grand e μ t 1 := by
    norm_num [grand]
    linarith [he.1]
  have hh' := mul_le_mul ht' hh hη.le (by linarith : 0 ≤ d t)
  linarith

theorem near_single {d μ : Series} {e : Energy} {l a b : ℤ} {p : ℝ}
    (h : Half μ p l) (hd : ∀ᶠ t in atTop, 1 ≤ d t) (he : Atomic e p)
    (ha : Legal 1 a) (hb : Legal 1 b) (h1 : Near d e μ 1 a) (h2 : Near d e μ 1 b) :
    LocalBound l 1 a b := by
  obtain ⟨x,y⟩ := one_half h hd he ha h1
  obtain ⟨s,t⟩ := one_half h hd he hb h2
  exact one_slot x y s t

end Coulomb
