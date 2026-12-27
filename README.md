# Zero-entropy C^r diffeomorphisms with expanding integral homology at every finite order

**Qian Peng and Peiwei Wu**  
December 27, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)  
[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25679287) · [Project repository](https://github.com/zxcipo753/zero-entropy-cr-diffeomorphisms-expanding-homology)

## The eight-dimensional example

Theorem 1 constructs zero-entropy diffeomorphisms on the simply connected closed smooth manifold

$$
M_8 = \#_2(S^2\times S^6)\ \#\ \#_2(S^3\times S^5).
$$

For every integer $r\ge 1$, one smooth reference map has a representative $F_r$ in its $C^r$ isotopy class with exactly **36 hyperbolic fixed points** and no other nonwandering points. Four saddles form a heteroclinic cycle. In one integral basis of $H_2(M_8;\mathbb Z)$ the action and the spectral radius on total real homology are

$$
(F_r)_{*,2}=A=\begin{pmatrix}2&1\\1&1\end{pmatrix},
\qquad \rho((F_r)_*)=\lambda=\frac{3+\sqrt5}{2}.
$$

Every orbit converges to a fixed point in each time direction. The examples answer [Bowen's Problem 12(b) and (c)](https://bowen.pims.math.ca/problem/problem-12/) negatively. The representative can vary with the regularity. Taking the next integer order gives membership at any prescribed finite nonintegral Hölder order above one.

## Comparing the constructions

| Example | Fundamental group | Hyperbolic fixed points | Saddles in the exhibited cycle | Lefschetz number of every positive iterate |
| --- | --- | ---: | ---: | ---: |
| Dimension 8, Theorem 1 | Trivial | 36 | 4 | 2 |
| Dimension 14, double, Theorem 2 | Infinite cyclic | 240 | 6 | 0 |
| Dimension 14, after surgery, Theorem 4 | Trivial | 182 | 6 | 2 |

In each construction the logarithmic derivative growth rates of $F_r$ and its inverse are both $cr$ for a positive constant fixed within that construction. The area estimate gives a lower bound of $(r/2)\log\lambda$ for each rate of any zero-entropy $C^r$ representative in the class. In dimension 14 the minimum entropy is zero at each finite order and $\log\lambda$ in the smooth class. In dimension eight the smooth lower bound holds, and attainment is left open.

## Reading the paper

- **Sections 2–12** give the two-register construction in dimension 14. Section 11 constructs a smooth entropy minimizer. Section 12 kills the clock generator by surgery.
- **Sections 13–17** replace the torus tube by a thickened page of the figure-eight open book. A moving coordinate system lets two successive reads use one three-vector. The dimensions are four for the suspended position, three for the register and one for the clock.
- **Sections 18–21** rule out returns around the shorter clock, normalize both northern tubes and perform surgery. The double has 64 fixed points. Removing 16 on each side and introducing two on each side gives 36. Section 21 identifies the smooth manifold and computes its integral homology action.
- **Section 22** bounds the least dimension between 5 and 8 among simply connected closed examples with finite hyperbolic nonwandering set and expanding homology. The trace argument, including the dimension-six constraint, assumes bounded Lefschetz numbers of iterates. Dimensions 5, 6 and 7 remain open in this class.
- **Proposition 22.2 and Appendix A** give restricted obstructions. The product bound of eight assumes a compact simply connected position manifold, a self-embedding, a common starting pole, a forward-invariant landing set and a nonzero sweep identified with absolute second homology. The appendix treats fixed linear projections and constant-rank compressions for the specified prediction scheme.

## Reproduction

Run the following commands in this directory with Tectonic and Python 3.8 or later. The bibliography is included in the source. The verification program uses only the Python standard library.

```sh
tectonic -X compile main.tex
python3 -I -B verify.py
```

The program checks both constructions and exits with status zero on success.

| Finite checks | Coverage |
| --- | --- |
| Dimension 14 | Integral blocks, duality, index sums, geometric margins, 1,080 phase triples, 324 scalar deliveries and 315 mixed Taylor coefficients through order eight in a polynomial model. |
| Dimension 8 | Surgery ranks, dual actions in a nonsymmetric basis, characteristic polynomial, 128 power traces, delay and gain inequalities, the later clock barrier, fixed-point counts by unstable dimension and cycle timing. |
| One-register prediction | 256 rational phases, 2,048 nonlinear transport cases and 1,536 forecast reconstructions. Synthetic histories, a cubic step and rational shears test the algebra and composition order. |

These checks take the topological identifications and fixed-point descriptions as inputs. The smooth constructions, uniform convergence, absence of additional nonwandering points, heteroclinic connections, entropy, surgery and obstruction arguments are proved in the manuscript.
