# Lean proofs for electron-number jumps

These files accompany [version 2.1](../paper.pdf). They verify implications for spectra, configurations, cuts and finite sequences under explicit hypotheses. The molecular operator estimates are proved in the paper.

## Lean 4.37.1

61 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following 10 declarations now depend on `Classical.choice`.

* `Coulomb.Octet.lowerScore`
* `Coulomb.Octet.simple`
* `Coulomb.Windows.spin_unit`
* `Coulomb.Windows.unit`
* `Coulomb.feasible`
* `Coulomb.fits_swap`
* `Coulomb.gap_two`
* `Coulomb.one_more`
* `Coulomb.parity`
* `Coulomb.takeFrom`

The following declaration no longer depends on `Classical.choice`, `Quot.sound`, and `propext`.

* `Coulomb.System`

401 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/f3fb970e6f01e81f038c635c18150669978c14e1).

## Statements and hypotheses

Names in the table belong to the namespace `Coulomb`. The scale for the intended system is the larger of 1 and the diameter. Energies have integer arguments. The legality predicate restricts the finite comparison to 0 through 2M, and the unrestricted minimum tests all nonnegative counts.

| Paper | Inputs | Verified conclusion |
| --- | --- | --- |
| Theorem 1.1 | [AnalysisInput and Split](Coulomb/Scales.lean) give atomic slope separation, subsequences, size and scale data, trial bounds for all allocations and realizing allocations for two counts. [Dissociation](Coulomb/Saturation.lean) gives two negative slopes, energy convergence and the flat tail. | [stable_jump and upper](Coulomb/UpperBound.lean) prove the uniform stability, binding and width conclusions. The proof includes the Euclidean averaging and strict sign argument, [swap](Coulomb/Swap.lean), descent, aggregation, induction over sizes and extraction of uniform thresholds. |
| Theorem 1.2 and Corollary 4.2 | A finite comparison with two strict minimizers and all counts realizable, together with [Responses](Coulomb/Responses.lean) for the two scaled profiles, high-sector divergence, atomic slopes and saturation. | [classical_face](Coulomb/ClassicalFace.lean) supplies a supporting line for the sector minima. [simultaneous and both_bound](Coulomb/BothSigns.lean) give the exact pairs for both signs at two ordered negative potentials along a sequence. The latter also uses dissociation and growing separation. |
| Lemma 6.2 and Section 8.2 | An increasing sequence of real coordinates and an arbitrary phase word. | The [interval formula](Coulomb/Rectangle.lean), [positivity for inverse distances](Coulomb/Repulsion.lean), [single-wall surplus](Coulomb/Intervals.lean), [length-two cost and rigidity](Coulomb/WallCost.lean) give the alternating chain comparison. |
| Lemma 8.1 and Theorem 1.3 | The [calibration](Coulomb/Balance.lean) supplies prefix locality, splitting bounds and finite grids. [DimerData](Coulomb/Dimers.lean) provides the classical margin, the residual identity, the physical scaling and the [insertion and localization comparisons](Coulomb/Filling.lean). | The proof chooses settings, controls phase changes, converts the ordered occupation data to counts, and [reties the endpoints](Coulomb/Retie.lean). [dimer_jump](Coulomb/Dimers.lean) concludes strict decrease through the number of dimers, a bound on the slope change, the exact minimizing pair and a gap to every other nonnegative count. |
| Theorem 1.4 and the local consequence of Theorem 1.1 | The general jump bound for the candidate counts. A separate exclusion of any two near-minimizers straddling an index for the curvature implication. | [small_candidates](Coulomb/LocalGap.lean) narrows the width and locations. [best_chord and strict_difference](Coulomb/Convexity.lean) deduce a quantitative second difference from the exclusion. [boundary_convexity](Coulomb/LocalGap.lean) derives the near-neutral and boundary bounds directly from AnalysisInput. |
| Proposition 7.1 | The fixed centers in three dimensions, all prices and the full set of 128 configurations. | [Inverse distances](Coulomb/OctetGeometry.lean), [price comparisons](Coulomb/OctetLoss.lean) and [the two families](Coulomb/OctetSymmetry.lean) yield the exact [piecewise formula](Coulomb/OctetSector.lean), [positivity interval and unique maximum](Coulomb/OctetOptimal.lean). The [nearest-distance normalization](Coulomb/OctetCoefficient.lean) has the same optimum. |
| Theorem 1.4, attainment and improvement at eight protons | [Spectral](Coulomb/OctetAttainment.lean) assumes the two atomic slopes, saturation after sixteen electrons and [trial and localization bounds](Coulomb/OctetBounds.lean) on the excess energies of individual allocations. | The [pair distance and geometry](Coulomb/OctetNuclei.lean) give the [limiting cell energies](Coulomb/OctetCells.lean). Minimization gives the two scaled profiles, including divergence for double occupation. [Quantitative attainment](Coulomb/OctetMargins.lean) gives both exact minimizing pairs and both intrinsic bounds. [Comparison](Coulomb/OctetComparison.lean) proves the change in pair distance and the factor of two along integer scales. |

The spectral inputs, atomic polarization, the arcsine placement, the margin and calibration of the full chain with supplementary points, and the asymptotic width estimates are in the paper. The geometric reduction for the minimum of eight and the [two finite exclusions](../README.md) use separate proofs and programs. The Lean audit does not certify those programs.
