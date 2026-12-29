import Coulomb.OctetSector

noncomputable section
namespace Coulomb.Octet

theorem reprice {u v : ℝ} (h : u ≤ v) {k : ℤ} (hl : 0 ≤ k) (hu : k ≤ 7) :
    profile v k ≤ profile u k ∧ profile u k + u ≤ profile v k + v := by
  obtain ⟨S,c,e,_⟩ := minimize u k hl hu
  obtain ⟨T,d,f,_⟩ := minimize v k hl hu
  have a := compare v c
  have b := compare u d
  constructor
  · apply le_trans a
    rw [e]
    unfold value
    split <;> linarith
  apply le_trans (add_le_add_left b u)
  rw [f]
  unfold value
  split <;> linarith

theorem to_left {v : ℝ} (h : v ≤ lo) : defect v ≤ 0 := by
  obtain ⟨a,b⟩ := two_values (v := lo) ⟨le_rfl,admissible.1.1.le.trans admissible.1.2.le⟩
  have x := (reprice (k := 3) h (by decide) (by decide)).1
  have y := (reprice (k := 5) h (by decide) (by decide)).1
  have z := compare v (by decide : count withoutSite = 4)
  rw [value,ite_eq_right (by decide : (0:Site) ∉ withoutSite)] at z
  unfold defect
  linarith only [a,b,x,y,z,show lo = energy left + energy right - 2*energy withoutSite from rfl]

theorem to_right {v : ℝ} (h : hi ≤ v) : defect v ≤ 0 := by
  obtain ⟨a,b⟩ := two_values (v := hi) ⟨admissible.1.1.le.trans admissible.1.2.le,le_rfl⟩
  have x := (reprice (k := 3) h (by decide) (by decide)).2
  have y := (reprice (k := 5) h (by decide) (by decide)).2
  have z := compare v (by decide : count withSite = 4)
  rw [value,ite_eq_left (by decide : (0:Site) ∈ withSite)] at z
  unfold defect
  linarith only [a,b,x,y,z,show hi = 2*energy withSite - energy left - energy right from rfl]

theorem defect_iff (v : ℝ) : 0 < defect v ↔ Window v := by
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun l => not_le.mpr h (to_left l)),
      lt_of_not_ge (fun r => not_le.mpr h (to_right r))⟩
  intro h
  rw [defect_formula ⟨h.1.le,h.2.le⟩]
  exact positive.mpr h

theorem optimal {v : ℝ} (h : v ≠ best) : defect v < defect best := by
  by_cases w : Window v
  · rw [defect_formula ⟨w.1.le,w.2.le⟩,
      defect_formula ⟨admissible.2.1.le,admissible.2.2.le⟩]
    exact tent_unique h
  exact (le_of_not_gt (mt (defect_iff _).mp w)).trans_lt ((defect_iff _).mpr admissible.2)

theorem doubled : 2 * defect (2/5) < defect best := by
  rw [defect_formula ⟨admissible.1.1.le,admissible.1.2.le⟩,
    defect_formula ⟨admissible.2.1.le,admissible.2.2.le⟩]
  exact improvement

end Coulomb.Octet
