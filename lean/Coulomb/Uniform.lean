import Coulomb.Scales
import Mathlib.Data.Int.Interval

noncomputable section
namespace Coulomb
open Filter Finset
variable {X : Type*} {T : System X}

def Side (p μ : ℝ) (l : ℤ) :=
  (l = 0 ∧ μ ≤ p) ∨ (l = 1 ∧ p ≤ μ)

def Approx (T : System X) (x : X) (μ δ : ℝ) (m a : ℤ) :=
  ∀ k, Legal m k →
    T.scale x * ((T.energy x a - μ*a) - (T.energy x k - μ*k)) ≤ δ

theorem approx_near {μ : Series} {x : ℕ → X} {m a : ℤ}
    (h : ∀ t, Approx T (x t) (μ t) (1/((t:ℝ)+1)) m a) :
    Near (T.scale ∘ x) (T.energy ∘ x) μ m a := by
  intro k hk ε hε
  have hr : Tendsto (fun t : ℕ => 1 / ((t:ℝ)+1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with t ht
  exact le_trans (h t _ hk) (le_of_lt ht)

def Works (T : System X) (p : ℝ) (m a b l : ℤ) (t : ℕ) :=
  ∀ (x : X) (μ : ℝ), T.size x = m → (t:ℝ) < T.sep x → Side p μ l →
    Approx T x μ (1/((t:ℝ)+1)) m a → Approx T x μ (1/((t:ℝ)+1)) m b → LocalBound l m a b

theorem approx_mono {x : X} {μ δ δ' : ℝ} {m a : ℤ} (h : Approx T x μ δ m a)
    (hδ : δ ≤ δ') : Approx T x μ δ' m a :=
  fun k hk => le_trans (h k hk) hδ

theorem works_eventually {p : ℝ} {m a b l : ℤ} (s : Step T p m)
    (ha : Legal m a) (hb : Legal m b) :
    ∀ᶠ t in atTop, Works T p m a b l t := by
  suffices ∃ t, Works T p m a b l t by
    obtain ⟨t,ht⟩ := this
    filter_upwards [eventually_ge_atTop t] with k htk
    intro x μ hx hsep h h1 h2
    have ht' : (t:ℝ) ≤ k := by exact_mod_cast htk
    have hd : 1/((k:ℝ)+1) ≤ 1/((t:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (add_le_add_right ht' 1)
    exact ht x μ hx (lt_of_le_of_lt ht' hsep) h (approx_mono h1 hd) (approx_mono h2 hd)
  by_contra hno
  have hn : ∀ t, ¬ Works T p m a b l t := not_exists.mp hno
  unfold Works at hn
  push_neg at hn
  choose x μ hs hsep hu h1 h2 hf using hn
  have hr : Run T m x :=
    ⟨hs,Or.inr (tendsto_atTop_mono (fun t => (hsep t).le) tendsto_natCast_atTop_atTop)⟩
  have hh : Half μ p l := by
    by_cases hl : l = 0
    · exact Or.inl ⟨hl,Eventually.of_forall fun t => ((hu t).resolve_right (fun g => by omega)).2⟩
    have h : ∀ t, l = 1 ∧ p ≤ μ t := fun t =>
      (hu t).resolve_left (fun g => hl g.1)
    exact Or.inr ⟨(h 0).1,Eventually.of_forall fun t => (h t).2⟩
  exact hf 0 (s hr hh ha hb (approx_near h1) (approx_near h2))

theorem uniform_threshold {p : ℝ} {m : ℤ} (s : Step T p m) :
    ∀ᶠ t in atTop, ∀ a, Legal m a → ∀ b, Legal m b → ∀ l, l = 0 ∨ l = 1 →
      Works T p m a b l t := by
  have all : ∀ᶠ t in atTop, ∀ a ∈ Icc (0:ℤ) (2*m), ∀ b ∈ Icc (0:ℤ) (2*m),
      ∀ l ∈ ({0,1} : Finset ℤ), Works T p m a b l t := by
    apply (eventually_all_finset _).mpr
    intro a ha
    apply (eventually_all_finset _).mpr
    intro b hb
    apply (eventually_all_finset _).mpr
    exact fun l _ => works_eventually s (mem_Icc.mp ha) (mem_Icc.mp hb)
  simpa only [mem_Icc, Legal,mem_insert,mem_singleton] using all

end Coulomb
