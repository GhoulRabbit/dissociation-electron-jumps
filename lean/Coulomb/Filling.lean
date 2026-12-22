import Coulomb.OrderedMolecule

noncomputable section
namespace Coulomb

/-- Bounds in physical units, after subtracting any nuclear constant.
A is the cost with at most one representative electron in each dimer. -/
structure Comparison (count : Phase → ℤ) (m : ℤ) (A : Phase → ℝ)
    (E : Spectrum) (u v ε : ℝ) : Prop where
  cost : u ≤ v
  strict : u + ε < 0
  insert : ∀ x, count x < m → ∃ y, count y = count x + 1 ∧ A y ≤ A x + u
  trial : ∀ x, E (count x) ≤ A x + ε
  localize : ∀ n : ℤ, 0 ≤ n →
    ∃ x, ∃ h : ℕ, n = count x + h ∧ A x + v*h ≤ E n

variable {cnt : Phase → ℤ} {m : ℤ} {A : Phase → ℝ} {E : Spectrum} {u v ε : ℝ}

theorem Comparison.fill (H : Comparison cnt m A E u v ε)
    (x : Phase) (j : ℕ) (h : cnt x + j ≤ m) :
    ∃ y, cnt y = cnt x + j ∧ A y ≤ A x + u*j := by
  induction j with
  | zero => exact ⟨x,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨y,hc,hy⟩ := ih (by omega)
    obtain ⟨z,hz,hz'⟩ := H.insert y (by omega)
    exact ⟨z,by omega,by push_cast; linarith⟩

theorem Comparison.bracket (H : Comparison cnt m A E u v ε)
    (n : ℤ) (hn : 0 ≤ n) (hm : n ≤ m) :
    ∃ y, cnt y = n ∧ A y ≤ E n ∧ E n ≤ A y + ε := by
  obtain ⟨x,j,hc,h⟩ := H.localize n hn
  obtain ⟨y,hy,h'⟩ := H.fill x j (by omega)
  have a := mul_le_mul_of_nonneg_right H.cost (Nat.cast_nonneg (α := ℝ) j)
  have b := H.trial y
  rw [hy,← hc] at b
  exact ⟨y,by omega,by linarith,b⟩

theorem Comparison.binds (H : Comparison cnt m A E u v ε) (n : ℤ)
    (hn : 1 ≤ n) (hm : n ≤ m) : E n < E (n-1) := by
  obtain ⟨x,hx,g,_⟩ := H.bracket (n-1) (by omega) (by omega)
  obtain ⟨y,hy,h⟩ := H.insert x (by omega)
  have b := H.trial y
  rw [show cnt y = n by omega] at b
  linarith [H.strict]

end Coulomb
