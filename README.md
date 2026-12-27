Archive: https://doi.org/10.5281/zenodo.25679288 (Concept DOI: https://doi.org/10.5281/zenodo.25679287)

# Zero-entropy C^r diffeomorphisms with expanding integral homology at every finite order

**Qian Peng and Peiwei Wu**  
December 27, 2026  
Correspondence via [z5682221@gmail.com](mailto:z5682221@gmail.com)

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py) · [Citation metadata](CITATION.cff)

## Result

There is a closed connected oriented smooth 14-manifold and a single smooth reference diffeomorphism such that, for each positive integer $r$, its isotopy class contains a $C^r$ diffeomorphism $F_r$ with zero topological entropy. Every invariant probability is supported on fixed points. In a fixed integral basis of $H_2(M;\mathbb Z)\cong\mathbb Z^2$, the induced automorphism is

$$
A=\begin{pmatrix}2&1\\1&1\end{pmatrix},
\qquad \rho((F_r)_*)=\lambda=\frac{3+\sqrt5}{2}.
$$

The representative may vary with $r$. The minimum entropy in the smooth class is $\log\lambda$. The logarithmic derivative growth rates of $F_r$ and its inverse equal $cr$ for a common $c>0$. For any zero-entropy representative of class $C^r$, both rates are at least $(r/2)\log\lambda$.

## Guide to the proof

Sections 2–4 suspend the coordinate loops of a torus and control two successive motions along a meridian. Sections 5–7 compare the waiting times, prove convergence in $C^r$ and show that overlapping observations deliver the same weighted prediction for a given read. Section 8 constructs one smooth double for all gains and proves that every invariant probability is supported on fixed points. Sections 9–11 compute the integral action, determine the derivative growth rates and exhibit a smooth entropy minimizer.

## Reproduction

From this directory, build the standalone manuscript with Tectonic and run the finite checks with Python 3.8 or later.

```sh
tectonic main.tex
python3 -I -B verify.py
```

The bibliography is part of the LaTeX source. Tectonic can build offline with the required TeX bundle cached by adding the option `-C`. The Python program uses only the standard library, needs no network access and exits with status zero after all checks pass.

| Checks | Scope |
| --- | --- |
| Integral matrices | Given the homology blocks from Section 9, check dual actions, ranks and the total characteristic polynomial by Newton identities. |
| Geometry | Check rational bounds for the tube, polar scales, register compression and common rounding, plus the flat cutoff recurrence through order 32. |
| Sampling | Check symbolic weight sums and 1,080 combinations of phase representatives, including endpoints, with all six possible two-read patterns. |
| Delays and convergence | Check translated bilinear inequalities, sample delay recurrences, convolution scaling and selected series exponents through order 1,000. |
| Register updates | Test 324 rational scalar examples with perturbed codes and both signs of the torus action. |
| Mixed derivatives | Compare 315 Taylor coefficients through total order eight with a partition calculation for a polynomial model of the two histories. |

The script checks finite identities and test cases. The construction of the manifold and flows, convergence at arbitrary order, homology identifications and entropy arguments are proved in the manuscript.

## Related papers

- Q. Peng and P. Wu, [Diffeomorphisms of arbitrary finite smoothness violating Shub's entropy conjecture](https://doi.org/10.5281/zenodo.25678363), December 27, 2026.
- Q. Peng and P. Wu, [A zero-entropy $C^1$ diffeomorphism with expanding integral homology](https://doi.org/10.5281/zenodo.25678783), December 27, 2026.
