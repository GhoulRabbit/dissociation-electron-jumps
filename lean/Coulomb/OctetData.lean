import Coulomb.ClassicalFace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation

namespace Coulomb.Octet
open Finset

abbrev Site := Fin 7
abbrev Config := Finset Site

/-- The three coordinates are in units of 1/20, 1/20 and √3/20. -/
def coord : Site → ℤ × ℤ × ℤ :=
  ![(-20, 0, 0),
    (20, 0, 0),
    (-18, 22, 0),
    (-18, -11, 11),
    (-18, -11, -11),
    (56, 0, 0),
    (84, 0, 0)]

def normSq (i j : Site) : ℤ :=
  ((coord i).1 - (coord j).1)^2 +
  ((coord i).2.1 - (coord j).2.1)^2 + 3 * ((coord i).2.2 - (coord j).2.2)^2

def weight : Site → Site → ℤ :=
  ![![0, 500000000000, 905357460425, 905357460425, 905357460425, 263157894736, 192307692307],
    ![0, 0, 455487518674, 455487518674, 455487518674, 555555555555, 312500000000],
    ![0, 0, 0, 524863881081, 524863881081, 259063880075, 191670792957],
    ![0, 0, 0, 0, 524863881081, 259063880075, 191670792957],
    ![0, 0, 0, 0, 0, 259063880075, 191670792957],
    ![0, 0, 0, 0, 0, 0, 714285714285],
    ![0, 0, 0, 0, 0, 0, 0]]

def left : Config := {0, 1, 6}
def right : Config := {2, 3, 4, 5, 6}
def count (S : Config) : ℤ := S.card
def score (S : Config) : ℤ :=
  (∑ i ∈ S, ∑ j ∈ S, weight i j)

theorem per_edge : ∀ i j : Site,
    (i < j → 0 < normSq i j ∧ 0 ≤ weight i j ∧
      (weight i j)^2 * normSq i j ≤ 20000000000000^2 ∧
      20000000000000^2 < (weight i j + 1)^2 * normSq i j) ∧
    (¬ i < j → weight i j = 0) := by decide +kernel

def withSite : Config := {0,2,5,6}
def withoutSite : Config := {1,2,3,6}

def groupOne : Finset Config := {withSite,{0,3,5,6},{0,4,5,6}}
def groupTwo : Finset Config := {withoutSite,{1,2,4,6},{1,3,4,6}}

theorem reference : count left = 3 ∧ count right = 5 ∧
    score left = 1004807692307 ∧ score right = 3641081376624 ∧
    score withSite = 2525843434785 ∧ score withoutSite = 2131680504343 := by decide +kernel

def lowerScore (v : ℤ) (S : Config) :=
  2 * (score S - if 0 ∈ S then v else 0) +
    (count S - 5) * (1004807692307 - v) + (3 - count S) * 3641081376624

set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem other_scores : ∀ S : Config, S ≠ left → S ≠ right →
    S ∉ groupOne → S ∉ groupTwo →
    17000000000 ≤ lowerScore 382000000000 S ∧
    17000000000 ≤ lowerScore 406000000000 S := by decide +kernel

end Coulomb.Octet
