import Coulomb.Ordered

noncomputable section
namespace Coulomb.Windows
open Finset

def alt (i : ℕ) : ℤ := ((i:ℤ)%2) - (((i:ℤ)+1)%2)

def spin (x : Phase) (i : ℕ) : ℤ := if x i then -alt i else alt i

def charge (x : Phase) (l r : ℕ) : ℤ := ∑ i ∈ Ico l r, spin x i

def surplus (x : Phase) (l r : ℕ) : ℝ :=
  ((charge x l r:ℝ)^2 - (charge (solid false) l r:ℝ)^2)/2

theorem unit (i : ℕ) : alt i = 1 ∨ alt i = -1 := by unfold alt; omega

theorem spin_unit (x : Phase) (i : ℕ) : spin x i = 1 ∨ spin x i = -1 := by
  unfold spin
  have := unit i
  split <;> omega

theorem ref_charge (l r : ℕ) (hl : l ≤ r) :
    charge (solid false) l r = (l:ℤ)%2 - (r:ℤ)%2 := by
  induction r, hl using Nat.le_induction with
  | base => simp [charge]
  | succ r hr ih =>
    unfold charge at *
    rw [sum_Ico_succ_top hr,ih]
    simp [spin,solid,alt]

theorem charge_parity (x : Phase) (l r : ℕ) (hl : l ≤ r) :
    charge x l r % 2 = ((r:ℤ)-l)%2 := by
  induction r, hl using Nat.le_induction with
  | base => simp [charge]
  | succ r hr ih =>
    unfold charge at *
    rw [sum_Ico_succ_top hr]
    have h := spin_unit x r
    omega

theorem surplus_nonneg (x : Phase) (l r : ℕ) : 0 ≤ surplus x l r := by
  by_cases h : l ≤ r
  · have hp := charge_parity x l r h
    have hr := ref_charge l r h
    have b : |charge (solid false) l r| ≤ |charge x l r| := by
      rw [abs_eq_max_neg,abs_eq_max_neg]
      omega
    have b' : |(charge (solid false) l r:ℝ)| ≤ |(charge x l r:ℝ)| := by exact_mod_cast b
    exact div_nonneg (sub_nonneg.mpr (sq_le_sq.mpr b')) (by norm_num)
  simp [surplus,charge,Ico_eq_empty_of_le (le_of_not_ge h)]

theorem uniform_charge (x : Phase) (l r : ℕ) (b : Bool)
    (u : ∀ i ∈ Ico l r, x i = b) :
    charge x l r = (if b then -1 else 1) * charge (solid false) l r := by
  unfold charge
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by cases b <;> simp [spin,solid,u i hi]

/-- Exactly one change, with odd run lengths to the window endpoints. -/
theorem single_wall (x : Phase) (l i r : ℕ) (h : l ≤ i) (g : i ≤ r)
    (e : (l:ℤ)%2 = (r:ℤ)%2) (o : (l:ℤ)%2 ≠ (i:ℤ)%2)
    (b : Bool) (u : ∀ j ∈ Ico l i, x j = b) (v : ∀ j ∈ Ico i r, x j = !b) :
    surplus x l r = 2 := by
  have h1 : charge x l r = charge x l i + charge x i r :=
    (sum_Ico_consecutive _ h g).symm
  rw [uniform_charge x l i b u,uniform_charge x i r (!b) v,
    ref_charge _ _ h, ref_charge _ _ g] at h1
  have H : charge x l r = 2 ∨ charge x l r = -2 := by
    cases b <;> norm_num at h1 <;> omega
  have t := ref_charge l r (h.trans g)
  have t0 : charge (solid false) l r = 0 := by omega
  rcases H with t'|t' <;> norm_num [surplus,t',t0]
end Coulomb.Windows
