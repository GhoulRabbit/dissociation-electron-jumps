import Coulomb.OctetLoss
import Coulomb.OctetSymmetry

noncomputable section
namespace Coulomb.Octet

theorem realizes (n : ℤ) (hn : 0 ≤ n) (hu : n ≤ 7) : ∃ S, count S = n := by
  have h : ∀ k : Fin 8, ∃ S, count S = (k.val : ℤ) := by decide +kernel
  simpa only [Int.toNat_of_nonneg hn] using h ⟨n.toNat, by omega⟩

theorem first_line (v : ℝ) {S : Config} (h : S ∈ groupOne) :
    loss v S = hi - v := by
  rw [loss,value,ite_eq_left (one_shape h).2,one_equal h,(one_shape h).1,hi]
  push_cast
  ring

theorem second_line (v : ℝ) {S : Config} (h : S ∈ groupTwo) :
    loss v S = v - lo := by
  rw [loss,value,ite_eq_right (two_shape h).2,two_equal h,(two_shape h).1,lo]
  push_cast
  ring

theorem uniform_gap {S : Config} {v : ℝ} (h : lo ≤ v ∧ v ≤ hi)
    (l : S ≠ left) (r : S ≠ right) : tent v ≤ loss v S := by
  by_cases h1 : S ∈ groupOne
  · rw [first_line v h1]; exact min_le_right _ _
  by_cases h2 : S ∈ groupTwo
  · rw [second_line v h2]; exact min_le_left _ _
  linarith only [tent_ceiling v,other_loss h l r h1 h2]

theorem exact_competitor (v : ℝ) : ∃ S, count S = 4 ∧ loss v S = tent v := by
  rcases le_total (hi-v) (v-lo) with h|h
  · exact ⟨withSite,by decide,(first_line v (by decide : withSite ∈ groupOne)).trans
      (min_eq_right h).symm⟩
  exact ⟨withoutSite,by decide,(second_line v (by decide : withoutSite ∈ groupTwo)).trans
    (min_eq_left h).symm⟩

theorem strict_iff (v : ℝ) :
    (∀ S, S ≠ left → S ≠ right → 0 < loss v S) ↔ Window v := by
  constructor
  · intro all
    obtain ⟨S,hs,eq⟩ := exact_competitor v
    have l : S ≠ left := by intro hl; rw [hl,reference.1] at hs; contradiction
    have r : S ≠ right := by intro hr; rw [hr,reference.2.1] at hs; contradiction
    exact positive.mp (eq ▸ all S l r)
  intro h _ l r
  exact (positive.mpr h).trans_le (uniform_gap ⟨h.1.le,h.2.le⟩ l r)

theorem price_gap {v : ℝ} (h : Window v) {S : Config} (hl : S ≠ left) (hr : S ≠ right) :
    value v left - slope v * count left < value v S - slope v * count S := by
  have hloss := (strict_iff v).mpr h S hl hr
  rw [loss_eq] at hloss
  linarith only [hloss]

theorem exposed_pair {v : ℝ} (h : Window v) :
    Face (spectrumOf count (potential v)) 7 3 5 (slope v) := by
  rw [potential_eq]
  have tie : value v left - slope v * count left =
      value v right - slope v * count right := by
    rw [reference.1,reference.2.1,left_value,right_value,slope]
    push_cast
    ring
  have eq := classical_face (q := count) (U := value v) (A := left) (B := right)
    (m := 7) (p := slope v)
    (by rw [reference.1]; norm_num)
    (by rw [reference.1,reference.2.1]; norm_num)
    (by rw [reference.2.1]; norm_num)
    realizes tie (fun _ hl hr => price_gap h hl hr)
  rwa [reference.1,reference.2.1] at eq

end Coulomb.Octet
