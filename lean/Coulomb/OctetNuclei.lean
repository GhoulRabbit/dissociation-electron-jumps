import Coulomb.OctetDrops

noncomputable section
namespace Coulomb.Octet
open Filter Topology

abbrev Price := {v : ℝ // 0 < v}
variable (P : Price)

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Nucleus := Option Site

def axis : Space := EuclideanSpace.single 0 1
def radius : ℝ := Real.sqrt (Real.sqrt (9 / (4*P.val)))
def factor (t : ℕ) : ℝ := (t:ℝ)^4

def siteOf : Nucleus → Site
  | none => 0
  | some i => i

def shift : Nucleus → ℝ
  | none => radius P / 2
  | some i => if i = 0 then -(radius P / 2) else 0

/-- Two nuclei symmetric about the first center, six unshifted nuclei. -/
def position (t : ℕ) (a : Nucleus) : Space :=
  factor t • point (siteOf a) + ((t:ℝ) * shift P a) • axis

theorem eight : Fintype.card Nucleus = 8 := by decide

theorem radius_pos : 0 < radius P := by
  have h := P.property
  unfold radius
  positivity

theorem radius_four : radius P ^ 4 = 9 / (4*P.val) := by
  have h := P.property
  unfold radius
  rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

theorem pair_distance (t : ℕ) :
    dist (position P t none) (position P t (some 0)) = (t:ℝ)*radius P := by
  simp only [position,shift,siteOf,if_true,dist_add_left]
  simp only [dist_eq_norm,
    ← sub_smul,norm_smul,axis,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_one,mul_one]
  rw [show (t:ℝ) * (radius P / 2) - t * -(radius P / 2) = t * radius P by ring]
  exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (radius_pos P).le)

theorem time_top : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

theorem factor_top : Tendsto factor atTop atTop :=
  (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp time_top

def normalized (t : ℕ) (a : Nucleus) : Space :=
  point (siteOf a) + ((((t:ℝ)^3)⁻¹ * shift P a)) • axis

theorem rescale (t : ℕ) (ht : 0 < t) (a : Nucleus) :
    position P t a = factor t • normalized P t a := by
  have h : (t:ℝ) ≠ 0 := by positivity
  unfold position normalized
  rw [smul_add,smul_smul,show factor t * (((t:ℝ)^3)⁻¹ * shift P a) =
    t * shift P a by unfold factor; field_simp; ring]

theorem normalized_limit (a : Nucleus) :
    Tendsto (fun t => normalized P t a) atTop (𝓝 (point (siteOf a))) := by
  have h := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp time_top
  have q := (h.inv_tendsto_atTop.mul_const (shift P a)).smul
    (tendsto_const_nhds (x := axis))
  simpa only [zero_mul,zero_smul,add_zero] using
    (tendsto_const_nhds (x := point (siteOf a))).add q

theorem scaled_distance (t : ℕ) (ht : 0 < t) (a b : Nucleus) :
    dist (position P t a) (position P t b) =
      factor t * dist (normalized P t a) (normalized P t b) := by
  rw [rescale P t ht a,rescale P t ht b,dist_smul₀,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ factor t by unfold factor; positivity)]

end Coulomb.Octet
