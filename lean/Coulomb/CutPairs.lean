import Coulomb.CutFlip
import Coulomb.CutGeneric

noncomputable section
namespace Coulomb
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem through_tight {w : ι → ι → ℝ} {r : ι → ℝ}
    (hr : Function.Injective r) (ht : ∀ t, cut w (pre r t) = 0) (y : ι) :
    cut w (insert y (pre r (r y))) = 0 := by
  have hi (i : ι) : i ∈ insert y (pre r (r y)) ↔ r i ≤ r y := by
    rw [mem_insert, pre_mem, ← hr.eq_iff, le_iff_eq_or_lt]
  let G := univ.filter (fun i => r y < r i)
  by_cases hg : G.Nonempty
  · obtain ⟨k,hk,hm⟩ := exists_min_image G r hg
    have hy : r y < r k := (mem_filter.mp hk).2
    have h : insert y (pre r (r y)) = pre r (r k) := by
      ext i
      rw [hi,pre_mem]
      refine ⟨fun h => lt_of_le_of_lt h hy,fun h => le_of_not_gt fun g => ?_⟩
      exact (not_le_of_gt h) (hm i (mem_filter.mpr ⟨mem_univ _,g⟩))
    rw [h,ht]
  · have h : insert y (pre r (r y)) = univ := by
      ext i
      simp only [hi,mem_univ,iff_true]
      exact le_of_not_gt fun g => hg ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩
    simp [h,cut]

variable {E : Type*} [NormedAddCommGroup E]

def interaction (z : ι → E) (h : ι → ℝ) (i j : ι) : ℝ :=
  h i * h j / ‖z i - z j‖

omit [Fintype ι] [DecidableEq ι] in
theorem interaction_symm (z : ι → E) (h : ι → ℝ) (i j : ι) :
    interaction z h i j = interaction z h j i := by
  rw [interaction,interaction,mul_comm,norm_sub_rev]

theorem cut_congr {z : ι → E} {h : ι → ℝ} {A B : Finset ι}
    (he : ∀ i, h i ≠ 0 → (i ∈ A ↔ i ∈ B)) :
    cut (interaction z h) A = cut (interaction z h) B := by
  unfold cut
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : h i = 0
  · simp [interaction,hi]
  by_cases hj : h j = 0
  · simp [interaction,hj]
  simp only [he i hi,he j hj]

theorem pair_nonpos {z : ι → E} (hz : Function.Injective z)
    {h : ι → ℝ} (hw : Valid (interaction z h)) {r : ι → ℝ}
    (hr : Function.Injective r) (ht : ∀ t, cut (interaction z h) (pre r t) = 0)
    (x y : ι) (hlt : r x < r y)
    (hadj : ∀ i, r x < r i → r i < r y → h i = 0) :
    h x * h y ≤ 0 := by
  let A := (pre r (r y)).erase x
  have hn : x ≠ y := fun e => hlt.ne (congrArg r e)
  have hx : x ∉ A := by simp [A]
  have hy : y ∉ A := by simp [A]
  have he : insert x A = pre r (r y) :=
    insert_erase ((pre_mem r _ x).mpr hlt)
  have ha : cut (interaction z h) A = cut (interaction z h) (pre r (r x)) := by
    apply cut_congr
    intro i hi
    simp only [A,mem_erase,pre_mem]
    constructor
    · rintro ⟨hne,hle⟩
      exact lt_of_not_ge (fun g => hi (hadj i (lt_of_le_of_ne g (hr.ne hne.symm)) hle))
    · exact fun g => ⟨fun e => g.ne (congrArg r e),lt_trans g hlt⟩
  have hf := flip (interaction_symm z h) hx hy hn
  rw [he,ha,ht,ht,through_tight hr ht] at hf
  have hwxy : interaction z h x y ≤ 0 := by linarith [hw (insert y A)]
  unfold interaction at hwxy
  simpa using (div_le_iff₀ (norm_sub_pos_iff.mpr (hz.ne hn))).mp hwxy

end Coulomb
