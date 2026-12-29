import Coulomb.OctetSeparation

noncomputable section
namespace Coulomb.Octet
open Filter Topology Finset

variable (P : Price)

abbrev Charge := Finset Nucleus

def sites (C : Charge) : Config := C.image siteOf
def simple (C : Charge) := ¬ (none ∈ C ∧ some 0 ∈ C)
def lift (S : Config) : Charge := S.image some

theorem project {C : Charge} (h : simple C) : Set.InjOn siteOf (C : Set Nucleus) := by
  intro a ha b hb eq
  by_contra ne
  rcases covered ne eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h ⟨ha,hb⟩
  · exact h ⟨hb,ha⟩

theorem project_count {C : Charge} (h : simple C) : count (sites C) = C.card := by
  unfold count sites
  rw [card_image_of_injOn (project h)]

theorem site_bound {C : Charge} (h : simple C) : C.card ≤ 7 := by
  rw [← card_image_of_injOn (project h)]
  simpa [Site] using card_le_univ (C.image siteOf)

theorem lift_simple (S : Config) : simple (lift S) := by
  simp [simple,lift]

theorem lift_sites (S : Config) : sites (lift S) = S := by
  unfold sites lift
  rw [image_image,show siteOf ∘ some = id by rfl,image_id]

def between (t : ℕ) (a b : Nucleus) : ℝ :=
  if siteOf a < siteOf b then (dist (position P t a) (position P t b))⁻¹ else 0

def atCenters (a b : Nucleus) : ℝ :=
  if siteOf a < siteOf b then (dist (point (siteOf a)) (point (siteOf b)))⁻¹ else 0

def cross (t : ℕ) (C : Charge) := ∑ a ∈ C, ∑ b ∈ C, between P t a b

theorem between_limit (a b : Nucleus) :
    Tendsto (fun t => factor t * between P t a b) atTop (𝓝 (atCenters a b)) := by
  by_cases h : siteOf a < siteOf b
  · simpa only [between,atCenters,ite_eq_left h] using (repulsion_limit P h.ne)
  simpa only [between,atCenters,ite_eq_right h,mul_zero] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

theorem cross_limit (C : Charge) :
    Tendsto (fun t => factor t * cross P t C) atTop
      (𝓝 (∑ a ∈ C, ∑ b ∈ C, atCenters a b)) := by
  simp only [cross,mul_sum]
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => between_limit P a b

theorem potential_of_simple {C : Charge} (h : simple C) :
    potential P.val (sites C) = (∑ a ∈ C, ∑ b ∈ C, atCenters a b)
      - if 0 ∈ sites C then P.val else 0 := by
  unfold potential sites
  simp only [sum_image (project h),atCenters]

end Coulomb.Octet
