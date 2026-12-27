# Zero-entropy C^r diffeomorphisms with expanding integral homology at every finite order

**Qian Peng and Peiwei Wu**  
December 27, 2026  
Correspondence via [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

[Archived paper](https://doi.org/10.5281/zenodo.25679288) · [Project](https://github.com/zxcipo753/zero-entropy-cr-diffeomorphisms-expanding-homology)

The archived paper proves the invariant-measure statement on the double. The manuscript here also treats the nonwandering set, hyperbolicity, cycles and a simply connected realization.

## Results

On one simply connected closed smooth 14-manifold, one isotopy class contains, for every positive integer $r$, a $C^r$ diffeomorphism $F_r$ whose nonwandering set consists entirely of finitely many hyperbolic fixed points. Every orbit converges to a fixed point in each time direction. The diffeomorphism satisfies Axiom A and has a heteroclinic cycle through six saddles. In a fixed integral basis of $H_2(M;\mathbb Z)\cong\mathbb Z^2$ the action and total homological spectral radius are

$$
A=\begin{pmatrix}2&1\\1&1\end{pmatrix},
\qquad \rho((F_r)_*)=\lambda=\frac{3+\sqrt5}{2}.
$$

In this isotopy class the minimum entropy is zero in every finite differentiability class and $\log\lambda$ in the smooth class. The logarithmic derivative growth rates in both directions equal $cr$ with one $c>0$. For integral $r\ge 1$, both rates of any zero-entropy $C^r$ representative are at least $(r/2)\log\lambda$.

## Proof guide

Sections 2–4 realize the torus action and control two successive motions along a meridian. Sections 5–7 show that the past and future delays satisfy $m=2n+O(1)$, establish convergence of the prediction series and bound the excursion of a lifted clock. Section 8 determines the nonwandering set and exhibits the cycle. Sections 9–11 give the integral action, derivative growth, smooth minimizer and exact regularity. Section 12 removes the clock generator by surgery along a trapped circle.

| Construction | Fundamental group | Hyperbolic fixed points of the examples | Lefschetz number of each positive power |
| --- | --- | ---: | ---: |
| Double, Theorem 1 | Infinite cyclic | 240 | 0 |
| After surgery, Theorem 3 | Trivial | 182 | 2 |

## Reproduction

The bibliography is part of the source. Run Tectonic from this directory. With a cached TeX bundle, the additional flag `-C` permits an offline build. The checks require Python 3.8 or later and only the standard library.

```sh
tectonic main.tex
python3 -I -B verify.py
```

| Finite checks | Scope |
| --- | --- |
| Integral matrices | Given the homology blocks, check ranks, dual actions including nonsymmetric basis changes, the characteristic polynomial on the double and Lefschetz numbers through the sixteenth power for both constructions. |
| Geometry | Check rational margins for the tube, pole scales, read tolerance, compression and rounding. Compare the cutoff derivative recurrence through order 32. |
| Sampling | Check symbolic weight sums and 1,080 triples of phase representatives including endpoints, with all six two-read patterns. |
| Delays and convergence | Check the contraction budget and representative strip endpoints and model exponents up to order 1,000. |
| Prediction | Check 324 scalar deliveries with nonzero residual data, both torus matrices and overlapping samples. |
| Fixed points | Given the list and multipliers, count fixed points and sum their indices. Check the clock slopes, two connection times and selected backward radii. |
| Mixed derivatives | Compare 315 Taylor coefficients through total order eight with differentiation by labelled partitions in a polynomial model of two histories. |

All general claims are proved analytically. The program does not construct or integrate the flows, determine the nonwandering set, prove convergence at arbitrary order, certify the cycle or perform the surgery. It takes the homological identifications and fixed-point descriptions as inputs.

## Related papers

- Q. Peng and P. Wu, [Diffeomorphisms of arbitrary finite smoothness violating Shub's entropy conjecture](https://doi.org/10.5281/zenodo.25678363), December 27, 2026.
- Q. Peng and P. Wu, [A zero-entropy $C^1$ diffeomorphism with expanding integral homology](https://doi.org/10.5281/zenodo.25678783), December 27, 2026.
