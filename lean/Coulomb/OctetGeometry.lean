import Coulomb.OctetEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Coulomb.Octet
open Finset

def point (i : Site) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(coord i).1 / (20:ℝ), (coord i).2.1 / (20:ℝ),
      Real.sqrt 3 * (coord i).2.2 / (20:ℝ)]

def value (v : ℝ) (S : Config) := energy S - if 0 ∈ S then v else 0

def potential (v : ℝ) (S : Config) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, if i < j then (dist (point i) (point j))⁻¹ else 0)
    - if 0 ∈ S then v else 0

theorem square_distance (i j : Site) :
    400 * (dist (point i) (point j))^2 = (normSq i j : ℝ) := by
  rw [EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Real.dist_eq,sq_abs]
  change 400 * (((coord i).1 / (20:ℝ) - (coord j).1 / (20:ℝ))^2 +
    (((coord i).2.1 / (20:ℝ) - (coord j).2.1 / (20:ℝ))^2 +
    (Real.sqrt 3 * (coord i).2.2 / (20:ℝ) - Real.sqrt 3 * (coord j).2.2 / (20:ℝ))^2)) = _
  unfold normSq
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem distance_pos {i j : Site} (h : i < j) : 0 < dist (point i) (point j) := by
  have hh : (0:ℝ) < normSq i j := by exact_mod_cast ((per_edge i j).1 h).1
  rw [← square_distance] at hh
  exact lt_of_le_of_ne dist_nonneg (fun he => by rw [← he] at hh; norm_num at hh)

theorem distinct : Function.Injective point := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact ((dist_pos.mp (distance_pos h)) eq).elim
  · exact h
  · exact ((dist_pos.mp (distance_pos h)) eq.symm).elim

theorem inverse_distance (i j : Site) :
    (if i < j then (dist (point i) (point j))⁻¹ else 0) = edge i j := by
  unfold edge
  split
  · have e : (normSq i j : ℝ) = (20 * dist (point i) (point j))^2 := by
      rw [← square_distance]
      ring
    rw [e,Real.sqrt_sq (by positivity)]
    rename_i h
    have hp := distance_pos h
    field_simp
  · rfl

theorem potential_eq (v : ℝ) : potential v = value v := by
  funext S
  simp only [potential,value,energy,inverse_distance]

end Coulomb.Octet
