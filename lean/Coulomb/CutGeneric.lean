import Coulomb.CutEuclid
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace Coulomb
open scoped RealInnerProductSpace
open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dense_good {v : E} (hv : v ≠ 0) : Dense {u : E | ⟪u,v⟫ ≠ 0} := by
  refine dense_iff_inter_open.mpr fun U ho ⟨a,ha⟩ => ?_
  by_cases h : ⟪a,v⟫ = 0
  · let f : ℝ → E := fun t => a + t • v
    have cf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have hi : (0:ℝ) ∈ f ⁻¹' U := by simpa [f] using ha
    obtain ⟨δ,hδ,hb⟩ := isOpen_iff.mp (ho.preimage cf) 0 hi
    have m : δ/2 ∈ ball (0:ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    refine ⟨f (δ/2),hb m, ?_⟩
    change ⟪a + (δ/2) • v,v⟫ ≠ 0
    rw [inner_add_left,h,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact mul_ne_zero (half_pos hδ).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  exact ⟨a,ha,h⟩

theorem generic_proj [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {z : ι → E} (hz : Function.Injective z) : ∃ u : E, Function.Injective (proj z u) := by
  let V : ι × ι → Set E := fun p => {u | p.1 = p.2 ∨ ⟪u,z p.1 - z p.2⟫ ≠ 0}
  have op (p : ι × ι) : IsOpen (V p) := by
    by_cases he : p.1 = p.2
    · simp [V,he]
    simp only [V,he,false_or]
    exact isOpen_ne_fun (continuous_id.inner continuous_const) continuous_const
  have den (p : ι × ι) : Dense (V p) := by
    by_cases he : p.1 = p.2
    · simp [V,he]
    simp only [V,he,false_or]
    exact dense_good (sub_ne_zero.mpr (hz.ne he))
  obtain ⟨u,hu⟩ := (dense_iInter_of_isOpen op den).nonempty
  refine ⟨u,fun {i j} hij => ?_⟩
  have hd : i = j ∨ ⟪u,z i - z j⟫ ≠ 0 := Set.mem_iInter.mp hu (i,j)
  exact hd.resolve_right (fun h => h (by rw [inner_sub_right]; exact sub_eq_zero.mpr hij))
end Coulomb
