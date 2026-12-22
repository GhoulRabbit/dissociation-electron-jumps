import Coulomb.Saturation

noncomputable section
namespace Coulomb
open Filter
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {T : System X} {p e d : ℝ} {m : ℤ}

def Gap (m a b : ℤ) : Prop :=
  ∃ L, (L = 0 ∨ L = m) ∧ L ≤ a ∧ b ≤ L + m ∧
    (2 ≤ b - a → (b - a)^2 + 2 ≤ min (a + b - 2*L) (2*L + 2*m - a - b)
      ∧ min (a + b - 2*L) (2*L + 2*m - a - b) ≤ m)

def Stable (T : System X) (m : ℤ) (R δ : ℝ) :=
  ∀ x, T.size x = m → R < T.sep x → ∀ (μ : ℝ) (a b : ℤ), Legal m a → Legal m b →
    a < b → Approx T x μ δ m a → Approx T x μ δ m b → Gap m a b

theorem stable_eventually (I : AnalysisInput T E p) (hm : 1 ≤ m) :
    ∀ᶠ t : ℕ in atTop, Stable T m t (1/((t:ℝ)+1)) := by
  have s : Step T p m := fun hx h ha hb h1 h2 => all_scales I hm hx h ha hb h1 h2
  filter_upwards [uniform_threshold s] with t ht
  intro x hx hs μ a b ha hb hab u v
  have hh : ∃ l, (l = 0 ∨ l = 1) ∧ Side p μ l := by
    rcases le_total μ p with h|h
    · exact ⟨0,Or.inl rfl,Or.inl ⟨rfl,h⟩⟩
    exact ⟨1,Or.inr rfl,Or.inr ⟨rfl,h⟩⟩
  obtain ⟨l,hl,h⟩ := hh
  exact jump hl (ht a ha b hb l hl x μ hx hs h u v) hab

/-- Uniform stability at the inverse diameter scale. -/
theorem stable_jump (I : AnalysisInput T E p) (hm : 1 ≤ m) :
    ∃ R δ : ℝ, 0 < δ ∧ Stable T m R δ := by
  obtain ⟨t, ht⟩ := (stable_eventually I hm).exists
  exact ⟨t,1/((t:ℝ)+1),by positivity,ht⟩

/-- Application of the analytic dissociation and splitting estimates to all sectors. -/
theorem upper (I : AnalysisInput T E p) (D : Dissociation T m e d) (hm : 1 ≤ m) :
    ∃ R : ℝ, ∀ x, T.size x = m → R < T.sep x →
      (∀ n : ℤ, 1 ≤ n → (Binds T x n ↔ n ≤ 2*m)) ∧
      (∀ μ : ℝ, μ < 0 → ∀ a b : ℤ, a < b → Ground T x μ a → Ground T x μ b →
        ∃ L, (L = 0 ∨ L = m) ∧ L ≤ a ∧ b ≤ L + m ∧
        (2 ≤ b - a → (b - a)^2 + 2 ≤ min (a + b - 2*L) (2*L + 2*m - a - b)
          ∧ min (a + b - 2*L) (2*L + 2*m - a - b) ≤ m)) := by
  obtain ⟨t,hs,hf,hb⟩ := ((stable_eventually I hm).and (D.tail.and (binding D))).exists
  refine ⟨t,fun x hx hsep => ⟨hb x hx hsep,?_⟩⟩
  intro μ hμ a b hab ga gb
  have f := hf x hx hsep
  exact hs x hx hsep μ a b (ground_legal f hm hμ ga) (ground_legal f hm hμ gb)
    hab (ground_approx ga (by positivity)) (ground_approx gb (by positivity))

end Coulomb
