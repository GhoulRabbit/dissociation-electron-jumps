import Coulomb.ScaledGap

noncomputable section
namespace Coulomb
open Finset

/-- Positions start at zero. An optional satellite immediately follows its host. -/
structure Chain where
  pos : ℕ → ℕ
  sat : ℕ → Bool
  first : pos 0 = 0
  step : ∀ i, pos (i+1) = pos i + 1 + (if sat i then 1 else 0)

namespace Chain

def change (a b : Bool) : ℕ := if a = b then 0 else 1

theorem jump_step (x : Phase) (i : ℕ) :
    turns x (i+1) = turns x i + change (x i) (x (i+1)) := by
  simp only [turns,sum_range_succ,change]

theorem triangle (a b c : Bool) : change a c ≤ change a b + change b c := by
  cases a <;> cases b <;> cases c <;> decide

def sample (C : Chain) (x : Phase) : Phase := fun i => x (C.pos i)
def extra (C : Chain) (x : Phase) (i : ℕ) : ℕ :=
  if C.sat i then change (x (C.pos i)) (x (C.pos i+1)) else 0
def mismatch (C : Chain) (x : Phase) (n : ℕ) : ℕ := ∑ i ∈ range n, C.extra x i
def defects (C : Chain) (x : Phase) (n : ℕ) : ℕ :=
  turns (C.sample x) n + C.mismatch x n

theorem insert_bound (C : Chain) (x : Phase) (n : ℕ) :
    turns x (C.pos n) ≤ turns (C.sample x) n + 2*C.mismatch x n := by
  induction n with
  | zero => simp [C.first,turns,mismatch]
  | succ n ih =>
    have a : C.mismatch x (n+1) = C.mismatch x n + C.extra x n := sum_range_succ _ _
    rw [a,jump_step (C.sample x)]
    unfold sample at *
    cases h : C.sat n with
    | false =>
      have e : C.pos (n+1) = C.pos n+1 := by simp [C.step,h]
      rw [e,jump_step x]
      omega
    | true =>
      have e : C.pos (n+1) = C.pos n+1+1 := by simp [C.step,h]
      have b := triangle (x (C.pos n+1)) (x (C.pos n)) (x (C.pos n+1+1))
      have c : change (x (C.pos n+1)) (x (C.pos n)) = C.extra x n := by
        simp [extra,h,change,eq_comm]
      rw [c] at b
      have f : C.extra x n = change (x (C.pos n)) (x (C.pos n+1)) := by simp [extra,h]
      rw [e,jump_step x,jump_step x]
      omega

theorem turns_to_defects (C : Chain) (x : Phase) (n : ℕ) :
    turns x (C.pos n) ≤ 2*C.defects x n := by
  unfold defects
  have := C.insert_bound x n
  omega

theorem flat_word (x : Phase) (n : ℕ) (h : turns x n = 0) :
    ∀ i ≤ n, x i = x 0 := by
  induction n with
  | zero => intro i hi; simp [Nat.eq_zero_of_le_zero hi]
  | succ n ih =>
    rw [jump_step] at h
    have hx : x n = x (n+1) := by
      by_contra e
      simp [change,e] at h
    intro i hi
    by_cases a : i ≤ n
    · exact ih (by omega) _ a
    have b : i = n + 1 := by omega
    rw [b,← hx]
    exact ih (by omega) _ le_rfl

end Chain
end Coulomb
