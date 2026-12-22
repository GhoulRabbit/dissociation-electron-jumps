import Coulomb.Atomic

noncomputable section
namespace Coulomb
open Filter Finset

structure System (X : Type*) where
  size : X → ℤ
  sep : X → ℝ
  scale : X → ℝ
  energy : X → ℤ → ℝ
  scale_one : ∀ x, 1 ≤ scale x

variable {X E : Type*} [NormedAddCommGroup E]

def Run (T : System X) (m : ℤ) (x : ℕ → X) :=
  (∀ t, T.size (x t) = m) ∧ (m = 1 ∨ Tendsto (T.sep ∘ x) atTop atTop)

structure Split (T : System X) (E : Type*) [NormedAddCommGroup E]
    (m a b : ℤ) (x : ℕ → X) where
  num : ℕ
  size : Fin num → ℤ
  small : ∀ i, 1 ≤ size i ∧ size i < m
  sum_size : ∑ i, size i = m
  y : Fin num → ℕ → X
  subrun : ∀ i, Run T (size i) (y i)
  ratio : ∀ i, Tendsto (fun t => T.scale (y i t) / T.scale (x t)) atTop (nhds 0)
  z : Fin num → E
  sep : Function.Injective z
  A : Fin num → ℤ
  B : Fin num → ℤ
  fitA : Fits size A
  fitB : Fits size B
  sumA : ∑ i, A i = a
  sumB : ∑ i, B i = b
  trial : Upper z size (T.scale ∘ x) (T.energy ∘ x) (fun i => T.energy ∘ y i)
  optA : Realized z size (T.scale ∘ x) (T.energy ∘ x) (fun i => T.energy ∘ y i) A
  optB : Realized z size (T.scale ∘ x) (T.energy ∘ x) (fun i => T.energy ∘ y i) B

structure AnalysisInput (T : System X) (E : Type*) [NormedAddCommGroup E] (p : ℝ) : Prop where
  atom : ∀ x, Run T 1 x → Atomic (T.energy ∘ x) p
  split : ∀ {m a b : ℤ} {x : ℕ → X}, 1 < m → Run T m x → Legal m a → Legal m b →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (Split T E m a b (x ∘ φ))

def Step (T : System X) (p : ℝ) (m : ℤ) : Prop :=
  ∀ {a b l : ℤ} {μ : Series} {x : ℕ → X}, Run T m x → Half μ p l →
    Legal m a → Legal m b →
    Near (T.scale ∘ x) (T.energy ∘ x) μ m a →
    Near (T.scale ∘ x) (T.energy ∘ x) μ m b → LocalBound l m a b

theorem scale_ge (T : System X) (x : ℕ → X) : ∀ᶠ t in atTop, 1 ≤ (T.scale ∘ x) t :=
  Filter.Eventually.of_forall fun t => T.scale_one (x t)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E]

theorem split_bound {T : System X} {m a b l : ℤ} {μ : Series} {p : ℝ} {x : ℕ → X}
    (s : Split T E m a b x) (ih : ∀ i, Step T p (s.size i))
    (h : Half μ p l)
    (na : Near (T.scale ∘ x) (T.energy ∘ x) μ m a)
    (nb : Near (T.scale ∘ x) (T.energy ∘ x) μ m b) :
    LocalBound l m a b := by
  have pa := lift_priced (μ := μ) s.trial s.optA (by rw [s.sum_size,s.sumA]; exact na)
  have pb := lift_priced (μ := μ) s.trial s.optB (by rw [s.sum_size,s.sumB]; exact nb)
  have hw := valid_cut s.fitA s.fitB pa pb
  have u : ∀ i, LocalBound l (s.size i) (s.A i) (s.B i) := by
    intro i
    have hd := (scale_ge T x).mono fun _ ht => lt_of_lt_of_le zero_lt_one ht
    have hu := (scale_ge T (s.y i)).mono fun _ ht => le_trans zero_le_one ht
    exact ih i (s.subrun i) h (s.fitA i) (s.fitB i)
      (descend s.fitA pa i _ hd hu (s.ratio i)) (descend s.fitB pb i _ hd hu (s.ratio i))
  have hfin := combine_shifted s.sep l s.size s.A s.B u hw
  rw [s.sum_size,s.sumA,s.sumB] at hfin
  exact hfin

theorem all_scales {T : System X} {p : ℝ} (I : AnalysisInput T E p)
    {m : ℤ} (hm : 1 ≤ m) : Step T p m := by
  suffices ∀ k : ℕ, ∀ n : ℤ, 1 ≤ n → n ≤ (k:ℤ) → Step T p n from
    @this m.toNat m hm (by omega)
  intro k
  induction k with
  | zero => intro n hn hn'; omega
  | succ k ih =>
    intro n hn hk a b l μ x hx h ha hb na nb
    rcases hn.eq_or_lt with e|e
    · subst n
      exact near_single h (scale_ge T x) (I.atom _ hx) ha hb na nb
    obtain ⟨φ,hφ,⟨s⟩⟩ := I.split e hx ha hb
    exact split_bound s (fun i => @ih _ (s.small i).1 (by have := (s.small i).2; omega))
      (half_sub h hφ) (near_sub na hφ) (near_sub nb hφ)

end Coulomb
