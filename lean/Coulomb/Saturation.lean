import Coulomb.Uniform

noncomputable section
namespace Coulomb
open Filter Finset

def baseEnergy (m : ℤ) (e d : ℝ) (k : ℤ) : ℝ :=
  e * (min k m : ℤ) + d * (max (k-m) 0 : ℤ)

theorem base_drop {m k : ℤ} {e d : ℝ} (he : e < 0) (hd : d < 0) :
    baseEnergy m e d k < baseEnergy m e d (k-1) := by
  by_cases h : k ≤ m
  · simp only [baseEnergy, min_eq_left h, min_eq_left (show k-1 ≤ m by omega),
      max_eq_right (show k - m ≤ 0 by omega),max_eq_right (show k - 1 - m ≤ 0 by omega)]
    push_cast
    linarith
  simp only [baseEnergy, min_eq_right (show m ≤ k by omega),
    min_eq_right (show m ≤ k-1 by omega),max_eq_left (show 0 ≤ k-m by omega),
    max_eq_left (show 0 ≤ k-1-m by omega)]
  push_cast
  linarith

variable {X : Type*}

def Flat (T : System X) (x : X) (m : ℤ) :=
  ∀ n : ℤ, 2*m < n → T.energy x n = T.energy x (2*m)

def Binds (T : System X) (x : X) (n : ℤ) :=
  T.energy x n < T.energy x (n - 1)

def Ground (T : System X) (x : X) (μ : ℝ) (a : ℤ) :=
  0 ≤ a ∧ ∀ k : ℤ, 0 ≤ k → T.energy x a - μ*a ≤ T.energy x k - μ*k

structure Dissociation (T : System X) (m : ℤ) (e d : ℝ) : Prop where
  first : e < 0
  second : d < 0
  convergence : ∀ k, Legal m k → ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
    ∀ x, T.size x = m → (t:ℝ) < T.sep x → |T.energy x k - baseEnergy m e d k| ≤ ε
  tail : ∀ᶠ t : ℕ in atTop, ∀ x, T.size x = m → (t:ℝ) < T.sep x → Flat T x m

variable {T : System X} {m k a : ℤ} {e d μ : ℝ} {x : X}

theorem drops (D : Dissociation T m e d) (hk : 1 ≤ k) (hk' : k ≤ 2*m) :
    ∀ᶠ t : ℕ in atTop, ∀ x, T.size x = m → (t:ℝ) < T.sep x → Binds T x k := by
  let ε := (baseEnergy m e d (k-1) - baseEnergy m e d k)/3
  have hp : 0 < ε := div_pos (sub_pos.mpr (base_drop D.first D.second)) (by norm_num)
  filter_upwards [D.convergence k ⟨by omega,hk'⟩ ε hp,
    D.convergence (k-1) ⟨by omega,by omega⟩ ε hp] with t h1 h2
  intro x hx hs
  have g := (abs_le.mp (h1 x hx hs)).2
  have f := (abs_le.mp (h2 x hx hs)).1
  unfold Binds
  unfold ε at g f hp
  linarith only [g,f,hp]

theorem binding (D : Dissociation T m e d) :
    ∀ᶠ t : ℕ in atTop, ∀ x, T.size x = m → (t:ℝ) < T.sep x →
      ∀ n : ℤ, 1 ≤ n → (Binds T x n ↔ n ≤ 2*m) := by
  have ha : ∀ᶠ t : ℕ in atTop, ∀ k ∈ Icc (1:ℤ) (2*m),
      ∀ x, T.size x = m → (t:ℝ) < T.sep x → Binds T x k :=
    (eventually_all_finset _).mpr (fun _ h => drops D (mem_Icc.mp h).1 (mem_Icc.mp h).2)
  filter_upwards [ha,D.tail] with t ht hf
  intro x hx hs n hn
  refine ⟨fun h => ?_, fun h => ht n (mem_Icc.mpr ⟨hn,h⟩) x hx hs⟩
  by_contra! hh
  have g := hf x hx hs
  have hk : T.energy x (n-1) = T.energy x (2*m) := by
    rcases (show 2*m ≤ n-1 by omega).eq_or_lt with he|he
    · rw [he]
    exact g _ he
  unfold Binds at h
  rw [hk,g _ hh] at h
  exact lt_irrefl _ h

theorem ground_legal (h : Flat T x m) (hm : 1 ≤ m) (hμ : μ < 0) (hg : Ground T x μ a) :
    Legal m a := by
  refine ⟨hg.1,?_⟩
  by_contra! hh
  have he := hg.2 (2*m) (by omega)
  rw [h _ hh] at he
  have h' : ((2*m:ℤ):ℝ) < a := by exact_mod_cast hh
  linarith only [he,mul_lt_mul_of_neg_left h' hμ]

theorem ground_approx (hg : Ground T x μ a) {δ : ℝ} (hδ : 0 ≤ δ) :
    Approx T x μ δ m a := by
  intro k hk
  exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (T.scale_one x))
    (sub_nonpos.mpr (hg.2 k hk.1))).trans hδ
end Coulomb
