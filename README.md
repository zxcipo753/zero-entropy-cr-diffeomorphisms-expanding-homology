# Zero-entropy C^r diffeomorphisms with expanding integral homology at every finite order

**Qian Peng and Peiwei Wu**  
First published December 27, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Revised manuscript source](main.tex) · [Archived v3.1.0 PDF](main.pdf) · [Lean proofs](lean4/) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25679287) · [Project repository](https://github.com/zxcipo753/zero-entropy-cr-diffeomorphisms-expanding-homology)

The revised source gives a smooth entropy minimizer in dimension eight and allows a prescribed even number of hyperbolic fixed points from 20 onwards. The PDF and citation version identify the previous release, v3.1.0. The new statements are in the source only. The [Lean companion](lean4/) was checked against [v3.0.0](https://doi.org/10.5281/zenodo.25681829). Its [manuscript hashes](lean4/manuscript.sha256) identify that baseline. Its [checksums](lean4/SHA256SUMS) cover the portable distribution of the companion.

## The eight-dimensional example

Theorem 1 constructs zero-entropy diffeomorphisms on the simply connected closed smooth manifold

$$
M_8 = \#_2(S^2\times S^6)\ \#\ \#_2(S^3\times S^5).
$$

For every integer $r\ge 1$ and every even integer $N\ge20$, the $C^r$ isotopy class of one smooth reference map contains a representative with exactly $N$ hyperbolic fixed points and no other nonwandering points. Write $F_r$ for such a representative at fixed $N$. The original construction with **36 points** is treated separately. Two disjoint heteroclinic cycles each pass through four saddles. In one integral basis of $H_2(M_8;\mathbb Z)$ the action and the spectral radius on total real homology are

$$
(F_r)_{*,2}=A=\begin{pmatrix}2&1\\1&1\end{pmatrix},
\qquad \rho((F_r)_*)=\lambda=\frac{3+\sqrt5}{2}.
$$

Every orbit converges to a fixed point in each time direction. The examples answer [Bowen's Problem 12(b) and (c)](https://bowen.pims.math.ca/problem/problem-12/) negatively. The representative can vary with the regularity and the count. One can also prescribe the exact differentiability order in the Hölder scale. We do not claim that 20 is optimal.

## Comparing the constructions

| Example | Fundamental group | Hyperbolic fixed points | Saddles per cycle (two cycles) | Lefschetz number of every positive iterate |
| --- | --- | ---: | ---: | ---: |
| Dimension 8, original clock | Trivial | 36 | 4 | 2 |
| Dimension 8, modified clock | Trivial | Any even $N\ge20$ | 4 | 2 |
| Dimension 14, double, Theorem 2 | Infinite cyclic | 240, 48 or any even $N\ge28$ | 6 | 0 |
| Dimension 14, after surgery, Theorem 4 | Trivial | 182, 38 or any even $N\ge28$ | 6 | 2 |

The lower bounds after surgery with the two specified cycles and unstable dimensions are 18 and 26, respectively. They follow from the local indices for the square. Attainment at these bounds is not established.

In each construction both logarithmic derivative growth rates are $cr$, with $c>0$ independent of $r$. In dimension eight one may take $8\log L_*$ or $2\log L_*$ as the coefficient for the same base, independently of the point count. The area estimate gives a lower bound of $(r/2)\log\lambda$ for each rate of every zero-entropy representative of integer order $r\ge1$ in the class. On both doubles and after surgery the minimum entropy is zero at every finite order and $\log\lambda$ in the smooth class.

## Reading the paper

- **Sections 2–12** give the two-register construction in dimension 14. Section 11 constructs a smooth entropy minimizer. Section 12 kills the clock generator by surgery.
- **Sections 13–17** replace the torus tube by a thickened page of the figure-eight open book. A moving coordinate system lets two successive reads use one three-vector. The dimensions are four for the suspended position, three for the register and one for the clock.
- **Sections 18–21** rule out returns around the shorter clock, normalize both northern tubes and perform surgery. With the original clock the double has 64 fixed points. Removing 16 on each side and introducing two on each side gives 36. Section 21 identifies the smooth manifold and its integral homology action, proves smooth attainment and gives the variants. When the register is large the modified clock ignores the second wait. The remaining 16 southern points and two new northern extrema, together with the circle equilibria, give the prescribed counts.
- **Section 22** bounds the least dimension between 5 and 8 among simply connected closed examples with finite hyperbolic nonwandering set and expanding homology. The trace argument, including the dimension-six constraint, assumes bounded Lefschetz numbers of iterates. The bounds describe what these arguments establish.
- **Proposition 22.2 and Appendix A** give restricted obstructions. The product bound of eight assumes a compact simply connected position manifold, a self-embedding, a common starting pole, a forward-invariant landing set and a nonzero sweep identified with absolute second homology. The appendix treats fixed linear projections and constant-rank compressions for the specified prediction scheme.

## What Lean proves

The [scope notes](lean4/SCOPE.md) and [exported statements](lean4/logs/statements.log) give the hypotheses of each result. The formalization covers parts of both original constructions. The 36-label count and original multiplier list apply to the original eight-dimensional clock and gain. The additional counts, alternative gain, exact orders and smooth minimizers are proved in the manuscript.

| Question | Proof in the companion | Input from the paper |
| --- | --- | --- |
| How does surgery affect the integral model? | [Surgery8](lean4/Shub/Surgery8.lean) computes the cyclic quotient, the kernel of the seam map, a split projection and the graded ranks. | The boundary maps, generators and topological identifications. |
| Where does the expansion occur? | [Dim8](lean4/Shub/Dim8.lean) proves the degree-two and total spectral radii are $\lambda$ and the alternating trace is 2 for every power. | Identification of these matrices with the action of $F_r$. |
| What do the fixed-point data imply? | [Index8](lean4/Shub/Index8.lean) counts 36 labels, checks the multiplier spectra for $L>4$ and computes the index sum. [Rates8](lean4/Shub/Rates8.lean) proves a conditional cocycle growth formula. | Exhaustion of the nonwandering set, local coordinates and the derivative cocycles. |
| Why does entropy vanish? | [Entropy8](lean4/Shub/Entropy8.lean) proves zero cover entropy for every homeomorphism of a nonempty compact metric space with finite nonwandering set. | Finiteness for the constructed map. |
| How do the two reads combine? | [Passage8](lean4/Shub/Passage8.lean) proves normalization, transport and old-memory estimates for one register. [V2Read](lean4/Shub/V2Read.lean) treats two-register prediction under step and sample bounds. | The actual samples and geometric estimates in the respective constructions. |

The manuscript carries out the $C^r$ smoothing and manifold surgery, proves the global nonwandering classification and constructs the heteroclinic cycles. In particular, identifying the algebraic and dynamical conclusions with **one diffeomorphism** remains part of the proof of Theorem 1 in the manuscript.

### The two-register clock

The legacy predicate `aligned` in [Delivery.lean](lean4/Shub/Delivery.lean) assumes off-row vanishing through an existential clock. A nonzero sample on another row would require two readings at least one unit apart in a window of width $4/5$. The predicate supplies no dynamical proof of that exclusion.

The [`sharp_read` proof](lean4/Shub/V2Read.lean) bypasses `aligned`. For a specified clock and update, `stripAligned` requires a visit to the selected window, an advance condition and support of nonzero samples in that window. Then `window_unique` proves uniqueness of the visit, `sharp_code` eliminates all other rows and [`v2_delivery`](lean4/Shub/V2Register.lean) bounds the delivery error. The selected-row identities, including zeros outside the observation image, and the gain and contraction bounds are hypotheses.

### Checking the Lean archive

The companion uses Lean 4.35.0 and [Mathlib at `56a00585`](lean4/lake-manifest.json). Its 44 Lean files comprise 42 project modules and two inspection scripts. The [331 named roots](lean4/roots.txt) comprise 210 theorems, 103 definitions and 18 abbreviations. All four [recorded checks](lean4/logs/stages.log) passed. These cover the cold project build, module replay with `leanchecker`, export replay with `leanchecker-paranoid` and independent checking of 54,551 declarations including dependencies by `nanoda_bin`. The [axiom report](lean4/logs/axioms.log) lists only `propext`, `Classical.choice` and `Quot.sound`.

```sh
cd lean4
shasum -a 256 -c SHA256SUMS
python3 audit.py
```

The audit checks the stored logs, checksums and exported proof and definition bodies. It does not rerun Lean. The [companion README](lean4/README.md) describes the portable driver and the archived evidence.

## Building the paper and running the finite checks

From the repository root, run pdfLaTeX twice to resolve cross-references. The bibliography is included in the source. The finite checks use only the Python standard library and require Python 3.8 or later.

```sh
pdflatex main.tex
pdflatex main.tex
python3 verify.py
```

| Finite checks | Coverage |
| --- | --- |
| Dimension 14 | Integral blocks, duality, index sums, geometric margins, 1,080 phase triples, 324 scalar deliveries and 315 mixed Taylor coefficients through order eight in a polynomial model. |
| Dimension 8 | Surgery ranks, dual actions in a nonsymmetric basis, characteristic polynomial, 128 power traces, delay and gain inequalities, the later clock barrier, fixed-point counts by unstable dimension and cycle timing. |
| Modified clock | Exact checks of both release thresholds, the alternative gain, selected circle counts and the two-register reductions and the local index sums for both dimensions. |
| One-register prediction | 256 rational phases, 2,048 nonlinear transport cases and 1,536 forecast reconstructions. Synthetic histories, a cubic step and rational shears test the algebra and composition order. |

The Python program uses the topological identifications and fixed-point descriptions as inputs. Its finite tests neither establish the smooth dynamics nor supply proof terms to Lean.
