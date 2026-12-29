import Coulomb.CutPairs
noncomputable section
namespace Coulomb
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem alternating {h r : ι → ℝ} (hr : Function.Injective r)
    (hu : ∀ i, h i ≠ 0 → h i = 1 ∨ h i = -1)
    (hp : ∀ x y, r x < r y → (∀ i, r x < r i → r i < r y → h i = 0) → h x * h y ≤ 0)
    (S : Finset ι) (hs : ∀ i ∈ S, h i ≠ 0)
    (ht : ∀ i ∈ S, ∀ j, r i < r j → h j ≠ 0 → j ∈ S) :
    (∑ i ∈ S, h i) ^ 2 ≤ 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨x,hx,hxm⟩ := exists_min_image S r he
      rw [← Finset.add_sum_erase S h hx]
      by_cases hd : (S.erase x).Nonempty
      · obtain ⟨y,hy,hym⟩ := exists_min_image (S.erase x) r hd
        obtain ⟨hne,hys⟩ := mem_erase.mp hy
        have hlt : r x < r y := lt_of_le_of_ne (hxm y hys) (hr.ne hne.symm)
        have hprod := hp x y hlt (by
          intro i hxi hiy
          by_contra hne'
          have hix : i ≠ x := fun e => hxi.ne' (congrArg r e)
          exact not_le_of_gt hiy (hym i (mem_erase.mpr ⟨hix,ht x hx i hxi hne'⟩)))
        have h0 : h x + h y = 0 := by
          rcases hu x (hs x hx) with e|e <;> rcases hu y (hs y hys) with f|f <;>
            (first | solve | norm_num [e,f] at hprod | norm_num [e,f])
        rw [← Finset.add_sum_erase (S.erase x) h hy,← add_assoc,h0,zero_add]
        apply ih _ (ssubset_trans (erase_ssubset hy) (erase_ssubset hx))
        · exact fun i hi => hs i (mem_erase.mp (mem_erase.mp hi).2).2
        · intro i hi j hij hj
          have hi' := (mem_erase.mp hi).2
          have hyj := lt_of_le_of_lt (hym _ hi') hij
          have hxj := lt_trans hlt hyj
          exact mem_erase.mpr ⟨fun e => hyj.ne' (congrArg r e),mem_erase.mpr
            ⟨fun e => hxj.ne' (congrArg r e),ht x hx _ hxj hj⟩⟩
      rw [not_nonempty_iff_eq_empty.mp hd, sum_empty, add_zero]
      rcases hu x (hs x hx) with e|e <;> norm_num [e]
    simp [not_nonempty_iff_eq_empty.mp he]

variable {E : Type*} [NormedAddCommGroup E] [Fintype ι]

theorem interaction_total [InnerProductSpace ℝ E] {z : ι → E} (hz : Function.Injective z)
    (h : ι → ℝ) :
    total (interaction z h) z = (∑ i, h i) ^ 2 - ∑ i, h i ^ 2 := by
  have aux (i j : ι) : ‖z i - z j‖ * interaction z h i j =
      h i * h j - if i = j then h i ^ 2 else 0 := by
    by_cases e : i = j
    · simp [e, interaction, pow_two]
    simp only [interaction, ite_eq_right e, sub_zero]
    exact mul_div_cancel₀ _ (norm_sub_pos_iff.mpr (hz.ne e)).ne'
  simp only [total,aux,sum_sub_distrib, sq, sum_mul_sum]
  simp

theorem interaction_bound [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] {z : ι → E} (hz : Function.Injective z)
    {h : ι → ℝ} (hw : Valid (interaction z h)) :
    (∑ i, h i) ^ 2 ≤ ∑ i, h i ^ 2 := by
  rw [← sub_nonpos,← interaction_total hz]
  exact total_le (interaction_symm z h) hw z

theorem signs_eq [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] {z : ι → E} (hz : Function.Injective z)
    {h : ι → ℝ} (hw : Valid (interaction z h))
    (hu : ∀ i, h i ≠ 0 → h i = 1 ∨ h i = -1)
    (he : (∑ i, h i) ^ 2 = ∑ i, h i ^ 2) : (∑ i, h i) ^ 2 ≤ 1 := by
  have hz0 : total (interaction z h) z = 0 := by rw [interaction_total hz,he,sub_self]
  obtain ⟨u,hr⟩ := generic_proj hz
  have hs := interaction_symm z h
  have ht := prefixes_tight hs hw (proj_tight hs hw hz0 u)
  let S := univ.filter (fun i => h i ≠ 0)
  have s : ∑ i ∈ S, h i = ∑ i, h i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hi'
    exact not_not.mp fun hh => hi' (mem_filter.mpr ⟨hi,hh⟩)
  rw [← s]
  apply alternating hr hu (pair_nonpos hz hw hr ht)
  · exact fun i hi => (mem_filter.mp hi).2
  · exact fun _ _ j _ hj => mem_filter.mpr ⟨mem_univ j,hj⟩
end Coulomb
