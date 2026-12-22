import Coulomb.Ordered

noncomputable section
namespace Coulomb.Chain
open Finset

/-- The lower word is 01 on successive pairs of chain sites. -/
def onPair (y : Phase) (i : ℕ) : ℕ :=
  (if y (2*i) then 1 else 0) + (if y (2*i+1) then 0 else 1)

def paired (y : Phase) (a : ℕ) : ℕ := ∑ i ∈ range a, onPair y i

theorem pair_cost (y : Phase) (i : ℕ) :
    onPair y i ≤ 1 + change (y (2*i)) (y (2*i+1)) ∧
    1 ≤ onPair y i + change (y (2*i)) (y (2*i+1)) := by
  unfold onPair
  cases y (2*i) <;> cases y (2*i+1) <;> decide

/-- Each pair of equal phases contributes one occupation.
Only phase changes inside pairs can alter that count. -/
theorem paired_bound (y : Phase) (a n : ℕ) (h : 2*a ≤ n+1) :
    paired y a ≤ a + turns y n ∧ a ≤ paired y a + turns y n := by
  induction a generalizing n with
  | zero => simp [paired]
  | succ a ih =>
    have q := ih (2*a-1) (by omega)
    have p := pair_cost y a
    have u : paired y (a+1) = paired y a + onPair y a := sum_range_succ _ _
    have v : Monotone (turns y) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [jump_step]
      omega
    have k := v (show 2*a-1 ≤ 2*a by omega)
    have b := v (show 2*a+1 ≤ n by omega)
    rw [jump_step] at b
    omega

def satellites (C : Chain) (b : ℕ) : ℕ :=
  ∑ i ∈ range b, if C.sat i then 1 else 0

def picked (C : Chain) (x : Phase) (b : ℕ) : ℕ :=
  ∑ i ∈ range b, if C.sat i then (if x (C.pos i+1) then 1 else 0) else 0

def number (C : Chain) (a : ℕ) (x : Phase) : ℤ :=
  ((paired (C.sample x) a : ℕ) : ℤ) + C.picked x (2*a)

theorem picked_le (C : Chain) (x : Phase) (b : ℕ) : C.picked x b ≤ C.satellites b := by
  apply sum_le_sum
  intro i _
  cases C.sat i <;> cases x (C.pos i+1) <;> decide

theorem pos_add (C : Chain) (b : ℕ) : C.pos b = b + C.satellites b := by
  induction b with
  | zero => simp [satellites,C.first]
  | succ b ih =>
    rw [C.step,ih]
    simp only [satellites,sum_range_succ]
    omega

theorem number_bound (C : Chain) (a n : ℕ) (h : 2*a = n+1) (x : Phase) :
    |(C.number a x : ℝ)-a| ≤ (C.satellites (2*a) : ℝ)+C.defects x n := by
  obtain ⟨f,g⟩ := paired_bound (C.sample x) a n h.le
  have u := C.picked_le x (2*a)
  apply abs_le.mpr
  unfold number defects
  constructor <;> push_cast
  · have v : (a:ℝ) ≤ paired (C.sample x) a + (turns (C.sample x) n:ℝ) := by exact_mod_cast g
    linarith [Nat.cast_nonneg (α := ℝ) (C.picked x (2*a)),
      Nat.cast_nonneg (α := ℝ) (C.satellites (2*a)),Nat.cast_nonneg (α := ℝ) (C.mismatch x n)]
  · have v : (paired (C.sample x) a:ℝ) ≤ a + (turns (C.sample x) n:ℝ) := by exact_mod_cast f
    have w : (C.picked x (2*a):ℝ) ≤ C.satellites (2*a) := by exact_mod_cast u
    linarith [Nat.cast_nonneg (α := ℝ) (C.mismatch x n)]

theorem number_rigid (C : Chain) (a n : ℕ) (h : 2*a = n+1) (last : C.sat n = false)
    (x : Phase) (e : C.defects x n = 0) :
    C.number a x = a ∨ C.number a x = (a:ℤ)+C.satellites (2*a) := by
  have hx := C.turns_to_defects x n
  have flat := flat_word x (C.pos n) (by omega)
  have low := paired_bound (C.sample x) a n h.le
  have hh : paired (C.sample x) a = a := by unfold defects at e; omega
  have eq : C.picked x (2*a) = if x 0 then C.satellites (2*a) else 0 := by
    have k : C.picked x (2*a) =
        ∑ i ∈ range (2*a), if C.sat i then (if x 0 then 1 else 0) else 0 := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      cases u : C.sat i with
      | false => simp
      | true =>
        have hl : i < n := by
          have q : i ≠ n := fun r => by subst i; simp [last] at u
          omega
        have mono : StrictMono C.pos := by
          apply strictMono_nat_of_lt_succ
          intro j
          rw [C.step]
          omega
        rw [flat (C.pos i+1) (mono hl)]
    rw [k]
    cases x 0 <;> simp [satellites]
  unfold number
  rw [hh,eq]
  cases x 0 <;> simp

end Coulomb.Chain
