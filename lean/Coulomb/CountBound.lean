import Coulomb.CutSigns
noncomputable section
namespace Coulomb
open Finset

def Bound (m a b : ℤ) : Prop :=
  0 ≤ a ∧ a ≤ m ∧ 0 ≤ b ∧ b ≤ m ∧
  (b-a)^2 ≤ a+b ∧ (b-a)^2 ≤ 2*m-a-b ∧
  (1 < (b-a)^2 → (b-a)^2 + 2 ≤ min (a+b) (2*m-a-b))

theorem one_slot {a b : ℤ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    Bound 1 a b := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals norm_num [Bound]

theorem parity (a b : ℤ) : (b-a)^2 % 2 = (a+b)%2 := by
  let x := (b-a)/2
  have h : b-a = 2*x ∨ b-a = 2*x+1 := by dsimp [x]; omega
  rcases h with h|h
  · have e : (b-a)^2 = 2 * (2*x^2) := by rw [h]; ring
    omega
  · have e : (b-a)^2 = 2 * (2*x^2 + 2*x) + 1 := by rw [h]; ring
    omega

theorem gap_two {m a b : ℤ} (h : (b-a)^2 < a+b) (k : (b-a)^2 < 2*m-a-b) :
    (b-a)^2+2 ≤ min (a+b) (2*m-a-b) := by
  have hp := parity a b
  omega

variable {ι : Type*} [Fintype ι]

theorem aggregate (m a b : ι → ℤ) (hc : ∀ i, Bound (m i) (a i) (b i))
    (hn : (∑ i, (b i - a i))^2 ≤ ∑ i, (b i-a i)^2)
    (ht : (∀ i, b i - a i ≠ 0 → b i - a i = 1 ∨ b i - a i = -1) →
      (∑ i, (b i - a i))^2 = ∑ i, (b i-a i)^2 → (∑ i, (b i - a i))^2 ≤ 1) :
    Bound (∑ i, m i) (∑ i, a i) (∑ i, b i) := by
  have ha : (∑ i, (b i-a i)^2) ≤ (∑ i, a i) + ∑ i, b i := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => (hc i).2.2.2.2.1
  have hb : (∑ i, (b i-a i)^2) ≤ 2 * (∑ i, m i) - (∑ i, a i) - ∑ i, b i := by
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_le_sum fun i _ => (hc i).2.2.2.2.2.1
  rw [Finset.sum_sub_distrib] at hn ht
  refine ⟨sum_nonneg (fun i _ => (hc i).1),sum_le_sum (fun i _ => (hc i).2.1),
    sum_nonneg (fun i _ => (hc i).2.2.1),sum_le_sum (fun i _ => (hc i).2.2.2.1),
    hn.trans ha,hn.trans hb,fun h => ?_⟩
  rcases hn.eq_or_lt with he | he
  · have ex : ∃ i, 1 < (b i-a i)^2 := by
      by_contra! hx
      apply not_le_of_gt h
      apply ht _ he
      intro i hi
      have hi' := hx i
      have e : -1 ≤ b i-a i ∧ b i-a i ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (b i-a i+1), sq_nonneg (b i-a i-1)]
      omega
    obtain ⟨j,hj⟩ := ex
    have g := (hc j).2.2.2.2.2.2 hj
    apply gap_two
    · rw [he,← sum_add_distrib]
      exact sum_lt_sum (fun i _ => (hc i).2.2.2.2.1) ⟨j,mem_univ _,by omega⟩
    · rw [he,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      exact sum_lt_sum (fun i _ => (hc i).2.2.2.2.2.1) ⟨j,mem_univ _,by omega⟩
  exact gap_two (he.trans_le ha) (he.trans_le hb)

end Coulomb
