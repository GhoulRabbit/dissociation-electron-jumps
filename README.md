# Sharp electron-number jumps for dissociating proton systems

Zirun Nie · Qiuzhen College, Tsinghua University · 19 December 2026 · Version 1.0

[Paper](paper.pdf) · [Source](paper.tex) · [Fixed version](https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/v1.0) · [Research page](https://ghoulrabbit.github.io/dissociation-electron-jumps/) · [Checks](check.py)

## How large can a jump in electron number be for widely separated protons?

Take the nonrelativistic Coulomb ground energy of spin-1/2 electrons with M clamped unit nuclei. At a negative chemical potential, suppose two minimizing counts a and b differ by k ≥ 2. At sufficiently large minimum separation for fixed M, both counts lie in one interval [L,L+M], L = 0 or M. Then k² + 2 ≤ min(a+b−2L, 2L+2M−a−b) ≤ M. Precisely the sectors 1 through 2M bind.

The largest jump is asymptotic to √M in the iterated dissociation limit. The same planar configurations attain the leading constant for both signs of the molecular charge. A hydride and a vacancy induce the same leading polarization energy on a neighboring neutral atom. Slow deformation of an alternating chain and cancellation of the field on long blocks reduce the number of extra protons.

## Prior work and scope

The paper treats the dissociation regime of [Goel’s first open question, Hexagon 2612.01736](https://hexagonmath.org/pdf/2612.01736v1) and develops the construction of [Jiang and Liu](https://hexagonmath.org/pdf/2612.01926v1) on both sides of neutrality. Related work includes [Paliwal’s integer-charge examples](https://github.com/betterclever/integer-charge-convexity) and [Di Marino, Lewin and Nenna on electron-number convexity](https://arxiv.org/abs/2409.08632). No equilibrium assumption is made. The unrestricted quantum upper bound remains open.

## 固定质子体系中电子数的跳跃有多大？

对固定的 M 个质子，先让最小核间距充分大，再考察 M 增长时的极值。电子数凸性失效所允许的最大跳跃宽度渐近为 √M。同一组平面核位置在正、负离子两侧都达到首项常数。证明还给出严格束缚的电子数范围和中性附近的凸性。一般核位置下的问题仍然开放。

## Verification

Exact checks use only the Python standard library. Run `python check.py`. Compile `paper.tex` twice with XeLaTeX using Times New Roman and TeX Gyre Termes Math.

The author set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the problem, reviewed the literature, developed the proofs and wrote the paper and the verification program.

## Citation

Zirun Nie (2026). *Sharp electron-number jumps for dissociating proton systems*. Version 1.0. https://github.com/GhoulRabbit/dissociation-electron-jumps/tree/v1.0
