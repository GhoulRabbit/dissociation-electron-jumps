# Sharp electron-number jumps for dissociating proton systems

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.1 · 23 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Lean statements and scope](lean/README.md) · [Rebuild log](lean/verification-4.37.1.json) · [Exact checks](checks.txt) · [Permanent version](https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/v2.1) · [Version 2.0](https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/v2.0) · [First version](https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/v1.0)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/f3fb970e6f01e81f038c635c18150669978c14e1). The manuscript remains at version 2.1. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Minimum proton count for failure of electron-number convexity

What is the minimum number of protons for a violation of electron-number convexity?

**Eight at complete dissociation.** Fix the number M of clamped unit-charge nuclei in three dimensions and let their minimum separation tend to infinity. For M ≤ 7 the energy is strictly convex through 2M electrons once separation is large enough. Its second differences at interior counts are bounded below by a positive constant depending on M divided by the larger of one and the diameter. For M = 8 the same configurations skip the counts 4 and 12, at different negative chemical potentials. The positive-ion construction is from [Jiang and Liu, Section 6.2](https://hexagonmath.org/pdf/2612.01926v1). The lower bound on the number of protons uses the two interval exclusions in Section 5. The minimum for unrestricted geometries remains open.

## Optimal spacing within the proton pair

[Proposition 7.1](paper.pdf#page=24) keeps the seven centers of Jiang and Liu fixed. Only the distance within the first pair varies. The classical defect is positive for precisely one open interval of prices. Its unique maximum is at the crossing of two four-site energies, at a price between 0.3941629304 and 0.3941629305. Relative to the original price 2/5, the optimal distance increases by 0.36% to 0.37%. For sufficiently large common outer scales, the defects at 4 and 12 electrons both more than double.

The [finite comparison](lean/Coulomb/OctetOptimal.lean) starts from the coordinates and includes all 128 subsets. Given the atomic energy inequalities, the trial and localization bounds and the flat tail, the [comparison of the two molecular configurations](lean/Coulomb/OctetComparison.lean) holds along positive integer scales. The analytic estimates are proved in the paper.

## Bounds on macroscopic electron jumps

How large can a macroscopic electron jump be?

The largest achievable width at dissociation is asymptotic to √M, even requiring the same planar configurations to achieve the leading constant for both signs of charge. The [upper bound](paper.pdf#page=2) covers arbitrary ratios between the different separation scales. General nuclear potentials in [Goel's Open Question 1](https://hexagonmath.org/pdf/2612.01736v1#page=19) remain outside the result.

## Integer coordinates of the nuclei

How large do the integer nuclear coordinates have to be?

For [Goel's Open Question 2](https://github.com/david44hello/paper_coulomb-fluctuations-positive-ions/tree/42bbefcb55acab721d22e8d28317b3a6fc96f1ca), the following planar constructions use 4N protons, with the two minimizing electron counts centered at N.

| Width | Bound on absolute coordinates |
| --- | --- |
| √(2N) (1 − O(1/log N)) | O(N log³ N) |
| √(2N) − O(log N) | O(N^(5/2) / log³ N) |

Both have a gap to every other count, and all counts from 1 through 2N bind. See [Theorems 1.3 and 1.4](paper.pdf#page=3). In the classical problem the second construction also improves the additive loss for a symmetric pair with prescribed one-half marginals.

## Revisions in version 2.0

The [first version of 19 December 2026](https://github.com/GhoulRabbit/dissociation-electron-jumps/blob/v1.0/paper.pdf) gave the asymptotic law and simultaneous jumps. Version 2.0 added stability under inverse-diameter errors, the sharp minimum at dissociation, the coordinate and additive estimates, and formal proofs of the stated implications. The chain is denser near the supplementary sites, so that a change of phase costs more there. Balancing the actual quantum corrections along prefixes avoids a loss proportional to the length of the chain.

## Reproduction of the finite comparisons

Run the following in the repository root with standard Python 3.11 or later, assertions enabled, and a C# compiler. For the last program use the .NET Framework compiler and runtime on Windows.

~~~sh
python check.py
python oneprice.py
python check_dimer.py
csc /checked+ /optimize+ Seven.cs
~~~

Run the resulting Seven.exe. With Mono the corresponding commands are below.

~~~sh
mcs -checked+ -optimize+ Seven.cs
mono Seven.exe
~~~

* [oneprice.py](oneprice.py) checks the six-point inequality with one nonpositive price by exact rational subdivision. It discards 13,880 terminal boxes.
* [Seven.cs](Seven.cs) checks the seven-center case with a common occupied point by integer enclosures. It discards 2,353,240 terminal boxes. Preserve checked arithmetic when rebuilding.
* [check.py](check.py) certifies all 126 competitors in the eight-proton example and checks the price interval, maximizing price, hydride trial, interval identity and block correction.
* [check_dimer.py](check_dimer.py) tests the prefix argument and change of slope on 16,344 words with interacting artificial residuals.

See the [expected output](checks.txt) and [Original checksums](https://github.com/GhoulRabbit/dissociation-electron-jumps/blob/f3fb970e6f01e81f038c635c18150669978c14e1/SHA256SUMS). The interval proofs enter Theorem 1.4. The synthetic residual tests are examples. Rebuild the 60 Lean modules with the [pinned dependencies](lean/README.md). The spectral, geometric and asymptotic inputs are proved in the paper. To typeset the paper, compile paper.tex twice with XeLaTeX, Times New Roman and TeX Gyre Termes Math.

## 电子数凸性失效所需的最少质子数

固定质子体系解离时，电子数凸性最少要几个质子才会失效？

在固定质子数、最小核间距趋于无穷的条件下，电子数凸性出现破坏最少需要八个质子。七个以内，对所有内点都得到严格凸性和与直径倒数成正比的下界。沿用 Jiang 和 Liu 的八质子构型，同一构型在电子数为 4 和 12 时都违反凸性。固定这七个中心，在相同且充分大的外部尺度下，把第一对质子的距离增大约 0.37%，两处违反凸性的幅度均超过原来的两倍。任意核间距时的最小数目仍然开放。大体系在中性两侧都达到平方根渐近上界。对 Goel 的整数坐标问题，保留原精度只需 O(N log³ N)，另可把跳跃宽度与 √(2N) 的差缩到 O(log N)。

## Citation

Zirun Nie (2026). Sharp electron-number jumps for dissociating proton systems. Version 2.1, 23 December 2026. https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/v2.1

I set the objective and requested reproducible checks. Astra, an AI assistant from OpenAI, developed the arguments and wrote the manuscript, Lean proofs and verification programs. See the paper for the acknowledgment.
