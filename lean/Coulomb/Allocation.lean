import Coulomb.Swap

noncomputable section
namespace Coulomb
open Finset Filter
variable {ι E : Type*} [NormedAddCommGroup E]

def Legal (m k : ℤ) : Prop := 0 ≤ k ∧ k ≤ 2*m
def Fits (m a : ι → ℤ) : Prop := ∀ i, Legal (m i) (a i)

theorem fits_swap [DecidableEq ι] {m a b : ι → ℤ}
    (ha : Fits m a) (hb : Fits m b) (A : Finset ι) : Fits m (takeFrom A a b) := by
  intro i
  by_cases hi : i ∈ A
  · simpa [takeFrom,hi] using hb i
  simpa [takeFrom,hi] using ha i

variable [Fintype ι]

theorem fits_sum {m a : ι → ℤ} (ha : Fits m a) : Legal (∑ i, m i) (∑ i, a i) := by
  refine ⟨sum_nonneg fun i _ => (ha i).1,?_⟩
  rw [mul_sum]
  exact sum_le_sum fun i _ => (ha i).2

abbrev Energy := ℕ → ℤ → ℝ
abbrev Series := ℕ → ℝ

def grand (e : Energy) (μ : Series) (t : ℕ) (n : ℤ) : ℝ :=
  e t n - μ t * n

def Near (d : Series) (e : Energy) (μ : Series) (m a : ℤ) : Prop :=
  ∀ n, Legal m n → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    d t * (grand e μ t a - grand e μ t n) ≤ ε

def scaleSites (d : Series) (F : ι → Energy) (μ : Series) (t : ℕ) (i : ι) (n : ℤ) :=
  d t * grand (F i) μ t n

def Priced (z : ι → E) (m : ι → ℤ) (d : Series)
    (F : ι → Energy) (μ : Series) (a : ι → ℤ) : Prop :=
  ∀ b, Fits m b → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    totalCost z m (scaleSites d F μ t) a ≤ totalCost z m (scaleSites d F μ t) b + ε

def Upper (z : ι → E) (m : ι → ℤ) (d : Series) (e : Energy) (F : ι → Energy) : Prop :=
  ∀ b, Fits m b → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    d t * (e t (∑ i, b i) - ∑ i, F i t (b i)) ≤ potential z m b + ε

def Realized (z : ι → E) (m : ι → ℤ) (d : Series) (e : Energy)
    (F : ι → Energy) (a : ι → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    potential z m a ≤ d t * (e t (∑ i, a i) - ∑ i, F i t (a i)) + ε

theorem priced_id (z : ι → E) (m a : ι → ℤ) (d : Series) (e : Energy)
    (F : ι → Energy) (μ : Series) (t : ℕ) :
    totalCost z m (scaleSites d F μ t) a =
      d t * grand e μ t (∑ i, a i) + potential z m a -
      d t * (e t (∑ i, a i) - ∑ i, F i t (a i)) := by
  simp only [totalCost,scaleSites,grand,← mul_sum,sum_sub_distrib,Int.cast_sum]
  ring

theorem lift_priced {z : ι → E} {m a : ι → ℤ} {d : Series} {e : Energy}
    {F : ι → Energy} {μ : Series} (hu : Upper z m d e F)
    (hr : Realized z m d e F a)
    (hn : Near d e μ (∑ i, m i) (∑ i, a i)) : Priced z m d F μ a := by
  intro b hb ε hε
  have h3 : 0 < ε/3 := by positivity
  filter_upwards [hu b hb _ h3,hr _ h3,hn _ (fits_sum hb) _ h3] with t hp hq hs
  rw [priced_id z m a d e, priced_id z m b d e]
  linarith only [hp,hq,hs]

theorem valid_cut [DecidableEq ι] {z : ι → E} {m a b : ι → ℤ} {d : Series}
    {F : ι → Energy} {μ : Series}
    (ha : Fits m a) (hb : Fits m b) (pa : Priced z m d F μ a) (pb : Priced z m d F μ b) :
    Valid (interaction z (charge b a)) := by
  intro A
  by_contra! h
  have h3 : 0 < cut (interaction z (charge b a)) A / 3 := by positivity
  obtain ⟨t,h1,h2⟩ := ((pa _ (fits_swap ha hb A) _ h3).and
    (pb _ (fits_swap hb ha A) _ h3)).exists
  linarith only [h,h1,h2,swap_cost z m (scaleSites d F μ t) a b A]

end Coulomb
