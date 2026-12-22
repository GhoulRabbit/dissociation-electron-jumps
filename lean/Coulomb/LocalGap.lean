import Coulomb.Convexity
noncomputable section
namespace Coulomb

/-- Even two nearly minimizing endpoints straddling an integer must
leave it three steps away from either end of its half. -/
theorem deep_sector {m l j u : ℤ} (g : Gap m l u) (a : l < j) (b : j < u) :
    6 ≤ m ∧ 3 ≤ j ∧ (j ≤ m-3 ∨ m+3 ≤ j) ∧ j ≤ 2*m-3 := by
  obtain ⟨L,h,h1,h2,H⟩ := g
  have k : 2 ≤ u-l := by omega
  obtain ⟨r,t⟩ := H k
  have sq : u-l+4 ≤ (u-l)^2+2 := by nlinarith
  have left : u-l+4 ≤ l+u-2*L := sq.trans (r.trans (min_le_left _ _))
  have right : u-l+4 ≤ 2*L+2*m-l-u := sq.trans (r.trans (min_le_right _ _))
  have many := sq.trans (r.trans t)
  omega

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {T : System X} {p : ℝ} {m : ℤ}

/-- A uniform lower bound for the discrete curvature at the ends and
the common boundary of the two ionization branches. -/
theorem boundary_convexity (I : AnalysisInput T E p) (hm : 1 ≤ m) :
    ∃ R c : ℝ, 0 < c ∧ ∀ x, T.size x = m → R < T.sep x →
      ∀ j : ℤ, 1 ≤ j → j < 2*m →
        (j ≤ 2 ∨ (m-2 ≤ j ∧ j ≤ m+2) ∨ 2*m-2 ≤ j) →
        c < T.scale x * (T.energy x (j-1) + T.energy x (j+1) - 2*T.energy x j) := by
  obtain ⟨R,δ,hδ,s⟩ := stable_jump I hm
  refine ⟨R,2*δ,by positivity,?_⟩
  intro x hx hR j hj ht near
  apply strict_difference hj ht hδ.le
  intro μ l u hl hu left right pl pu
  have h := deep_sector (s x hx hR μ l u hl hu (left.trans right) pl pu) left right
  omega

/-- When there are at most seven protons, the general cut bound leaves
only width two and only sectors at distances three or four from neutrality. -/
theorem small_candidates {m l j u : ℤ} (g : Gap m l u) (small : m ≤ 7)
    (a : l < j) (b : j < u) :
    (m = 6 ∨ m = 7) ∧ l = j-1 ∧ u = j+1 ∧
      (j = m-4 ∨ j = m-3 ∨ j = m+3 ∨ j = m+4) := by
  have h := deep_sector g a b
  obtain ⟨L,_,_,_,H⟩ := g
  obtain ⟨r,t⟩ := H (by omega)
  have h2 := r.trans t
  have k : u-l ≤ 2 := by
    by_contra! hi
    have ge : 3 ≤ u-l := by omega
    nlinarith
  omega

end Coulomb
