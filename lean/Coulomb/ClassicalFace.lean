import Coulomb.BothSigns
noncomputable section
namespace Coulomb
open Finset Filter

variable {X : Type*} [Fintype X]

def feasible (q : X → ℤ) (n : ℤ) : Finset X := univ.filter (fun J => q J = n)

def spectrumOf (q : X → ℤ) (U : X → ℝ) (n : ℤ) : ℝ := by
  classical
  exact if h : (feasible q n).Nonempty then (feasible q n).inf' h U else 0

theorem sector_value (q : X → ℤ) (U : X → ℝ) (n : ℤ) (h : ∃ J, q J = n) :
    ∃ I, q I = n ∧ spectrumOf q U n = U I ∧ ∀ J, q J = n → U I ≤ U J := by
  classical
  have hf : (feasible q n).Nonempty := by simpa [feasible,Finset.Nonempty] using h
  obtain ⟨I,hI,eq⟩ := exists_mem_eq_inf' hf U
  unfold spectrumOf
  rw [dite_eq_left hf]
  refine ⟨I,(mem_filter.mp hI).2,eq,?_⟩
  intro J hJ
  rw [← eq]
  exact inf'_le U (by simp [feasible,hJ])

/-- A unique pair of minimizing configurations exposes the corresponding
counts for the lower envelope of all configurations of each size. -/
theorem classical_face {q : X → ℤ} {U : X → ℝ} {m : ℤ} {p : ℝ} {A B : X}
    (ha : 0 ≤ q A) (hw : q A < q B) (hb : q B ≤ m)
    (cover : ∀ n, 0 ≤ n → n ≤ m → ∃ J, q J = n)
    (tie : U A - p*q A = U B - p*q B)
    (strict : ∀ J, J ≠ A → J ≠ B → U A - p*q A < U J - p*q J) :
    Face (spectrumOf q U) m (q A) (q B) p := by
  have aux (n : ℤ) (hn : 0 ≤ n) (hm : n ≤ m) :
      U A-p*q A ≤ tilt (spectrumOf q U) p n := by
    obtain ⟨I,hi,hf,_⟩ := sector_value q U n (cover n hn hm)
    unfold tilt
    rw [hf,← hi]
    by_cases i : I = A
    · rw [i]
    by_cases j : I = B
    · rw [j,tie]
    exact (strict I i j).le
  have z (J : X) : tilt (spectrumOf q U) p (q J) ≤ U J-p*q J := by
    obtain ⟨I,_,h1,h2⟩ := sector_value q U (q J) ⟨J,rfl⟩
    unfold tilt
    rw [h1]
    linarith only [h2 J rfl]
  have low := le_antisymm (z A) (aux _ ha (hw.le.trans hb))
  have high := le_antisymm (z B) (tie ▸ aux _ (ha.trans hw.le) hb)
  refine ⟨ha,hw,hb,low.trans (tie.trans high.symm),?_⟩
  intro k hk hm hk1 hk2
  obtain ⟨I,hi,hf,_⟩ := sector_value q U k (cover k hk hm)
  rw [low]
  unfold tilt
  rw [hf,← hi]
  exact strict I (fun x => hk1 (hi.symm.trans (congrArg q x)))
    (fun x => hk2 (hi.symm.trans (congrArg q x)))
end Coulomb
