import Coulomb.UpperBound
import Coulomb.Retie
noncomputable section
namespace Coulomb
open Finset
variable {F : ℤ → ℝ} {b l j u i : ℤ}

def spanValue (F : ℤ → ℝ) (j l u : ℤ) :=
  tilt F (chord F l u) l + chord F l u * j

theorem span_right (h : l < u) :
    spanValue F j l u = tilt F (chord F l u) u + chord F l u * j := by
  rw [spanValue,secant_tie h]

theorem lower_left (hl : l < j) (hj : j < u) (hi : i < j)
    (h : tilt F (chord F l u) i < tilt F (chord F l u) u) :
    spanValue F j i u < spanValue F j l u := by
  have iu := hi.trans hj
  have a := secant_tie (F := F) iu
  unfold tilt at h a
  have inc : chord F l u < chord F i u := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr (show (i:ℝ) ≤ u by exact_mod_cast iu.le))
    linarith only [a,h]
  rw [span_right iu,span_right (hl.trans hj)]
  unfold tilt
  linarith only [mul_lt_mul_of_pos_right inc (sub_pos.mpr (show (j:ℝ) < u by exact_mod_cast hj))]

theorem lower_right (hl : l < j) (hi : j < i)
    (h : tilt F (chord F l u) i < tilt F (chord F l u) l) :
    spanValue F j l i < spanValue F j l u := by
  have li := hl.trans hi
  have a := secant_tie (F := F) li
  unfold tilt at h a
  have dec : chord F l i < chord F l u := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr (show (l:ℝ) ≤ i by exact_mod_cast li.le))
    linarith only [a,h]
  unfold spanValue tilt
  linarith only [mul_lt_mul_of_pos_right dec (sub_pos.mpr (show (l:ℝ) < j by exact_mod_cast hl))]

/-- A chord of least height at j among all chords spanning j has no
points below the line, except possibly the point at j itself. -/
theorem best_chord (F : ℤ → ℝ) (hj : 1 ≤ j) (hb : j < b) :
    ∃ l u : ℤ, 0 ≤ l ∧ l < j ∧ j < u ∧ u ≤ b ∧
      spanValue F j l u ≤ (F (j-1)+F (j+1))/2 ∧
      ∀ i, 0 ≤ i → i ≤ b → i ≠ j →
        tilt F (chord F l u) l ≤ tilt F (chord F l u) i := by
  let P := Icc (0:ℤ) (j-1) ×ˢ Icc (j+1) b
  have pair {l u : ℤ} : (l,u) ∈ P ↔ 0 ≤ l ∧ l < j ∧ j < u ∧ u ≤ b := by
    simp only [P,mem_product,mem_Icc]
    omega
  have key : (j-1,j+1) ∈ P := pair.mpr (by omega)
  obtain ⟨⟨l,u⟩,mem,least⟩ := exists_min_image P (fun v => spanValue F j v.1 v.2) ⟨_,key⟩
  obtain ⟨a,c,d,e⟩ := pair.mp mem
  refine ⟨l,u,a,c,d,e,?_,?_⟩
  · refine (least _ key).trans ?_
    change spanValue F j (j-1) (j+1) ≤ _
    have eq := secant_tie (F := F) (show j-1 < j+1 by omega)
    unfold spanValue tilt
    unfold tilt at eq
    push_cast at eq ⊢
    linarith only [eq]
  intro i hi he ne
  by_contra! h
  rcases lt_or_gt_of_ne ne with k|k
  · rw [secant_tie (c.trans d)] at h
    exact not_lt.mpr (least (i,u) (pair.mpr ⟨hi,k,d,e⟩)) (lower_left c d k h)
  exact not_lt.mpr (least (l,i) (pair.mpr ⟨a,c,k,he⟩)) (lower_right c k h)

variable {T : System X} {x : X} {δ : ℝ} {m : ℤ}

/-- A dip of size 2δ/scale in a second difference produces non-adjacent
δ-near minimizers for a common slope. -/
theorem deficit_pair (hj : 1 ≤ j) (hb : j < 2*m) (hδ : 0 ≤ δ)
    (h : T.scale x * (T.energy x (j-1) + T.energy x (j+1) - 2*T.energy x j) ≤ 2*δ) :
    ∃ (p : ℝ) (l u : ℤ), Legal m l ∧ Legal m u ∧ l < j ∧ j < u ∧
        Approx T x p δ m l ∧ Approx T x p δ m u := by
  obtain ⟨l,u,a,c,d,e,g,hg⟩ := best_chord (T.energy x) hj hb
  let p := chord (T.energy x) l u
  have hk : Approx T x p δ m l := by
    intro i hi
    change T.scale x * (tilt (T.energy x) p l - tilt (T.energy x) p i) ≤ δ
    have hs := le_trans zero_le_one (T.scale_one x)
    by_cases ne : i = j
    · subst i
      unfold spanValue at g
      unfold tilt at g ⊢
      unfold p
      linarith only [h,mul_le_mul_of_nonneg_left g hs]
    exact (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (hg i hi.1 hi.2 ne))).trans hδ
  refine ⟨p,l,u,⟨a,by omega⟩,⟨by omega,e⟩,c,d,hk,?_⟩
  intro i hi
  change T.scale x * (tilt (T.energy x) (chord (T.energy x) l u) u - tilt (T.energy x) p i) ≤ δ
  rw [← secant_tie (c.trans d)]
  exact hk i hi

theorem strict_difference (hj : 1 ≤ j) (hb : j < 2*m) (hδ : 0 ≤ δ)
    (exclude : ∀ (p : ℝ) (l u : ℤ), Legal m l → Legal m u → l < j → j < u →
        Approx T x p δ m l → Approx T x p δ m u → False) :
    2*δ < T.scale x * (T.energy x (j-1) + T.energy x (j+1) - 2*T.energy x j) := by
  by_contra! h
  obtain ⟨p,l,u,hl,hu,lt,gt,a,c⟩ := deficit_pair hj hb hδ h
  exact exclude p l u hl hu lt gt a c

end Coulomb
