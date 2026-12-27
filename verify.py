#!/usr/bin/env python3
"""Finite checks for the accompanying manuscript, using only Python 3.8+ and exact arithmetic.

This program checks identities, finite decompositions and test instances.
It does not construct a manifold, certify a uniform jet estimate, or compute
entropy. The unbounded and geometric arguments are in the accompanying proof.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, factorial
import sys


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def mm(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def blocks(*args):
    n = sum(map(len, args))
    result = []
    off = 0
    for block in args:
        for row in block:
            result.append((0,)*off + tuple(row) + (0,)*(n-off-len(block)))
        off += len(block)
    return tuple(result)


def power(a, n):
    ret = eye(len(a))
    while n:
        if n & 1:
            ret = mm(ret, a)
        a = mm(a, a)
        n //= 2
    return ret


def poly_mul(a, b):
    coeff = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            coeff[i+j] += x*y
    return coeff


A = ((2, 1), (1, 1))
AINV = ((1, -1), (-1, 2))


def check_homology():
    check(mm(A, AINV) == mm(AINV, A) == eye(2), "integral inverse")
    # Reduced suspension of ranks (1,2,1), then the clock product.
    w = {0: eye(1), 2: A, 3: eye(1)}
    t = [blocks(w.get(i, ()), w.get(i-1, ())) for i in range(5)]
    check([len(x) for x in t] == [1, 1, 2, 3, 1], "half ranks")
    dual = [eye(1), eye(1), AINV, blocks(eye(1), AINV), eye(1)]
    for x, y in zip(t, dual):
        check(mm(tuple(zip(*x)), y) == eye(len(x)), "inverse transpose")
    full = t + [()]*5 + dual[::-1]
    check(len(full) == 15 and full[2] == A and full[12] == AINV, "degrees")
    a = blocks(*full)
    check(len(a) == 16 and sum((-1)**i*len(x) for i, x in enumerate(full)) == 0,
          "rank and Euler characteristic")
    # Independently recover coefficients of the full matrix by Newton identities.
    p, traces, coeff = eye(16), [0], [1]
    for k in range(1, 17):
        p = mm(p, a)
        traces.append(sum(row[i] for i, row in enumerate(p)))
        term = -sum(traces[j]*coeff[k-j] for j in range(1, k+1))
        check(term % k == 0, "integrality")
        coeff.append(term//k)
        check(sum((-1)**i * sum(row[l] for l, row in enumerate(power(x, k)))
                  for i, x in enumerate(full)) == 0, "Lefschetz cancellation")
    expected = [1]
    for factor in [[1, -1]]*8 + [[1, -3, 1]]*4:
        expected = poly_mul(expected, factor)
    check(coeff == expected, "characteristic polynomial")
    check(1 + 7 + 2*3 == 14, "dimension")
    print("Integral action: rank 16, H2 action A, (x-1)^8 (x^2-3x+1)^4")


def check_geometry():
    # pi < 22/7 and ||A^(+/-1)|| < 3. The latter follows from the quadratic.
    pi_hi = F(22, 7)
    ell = F(1, 10**6)
    check(6*(2*pi_hi)**2*9 < 3000, "second derivative of moving core")
    check(2*6*ell*1500 == 6*ell*3000 < F(16, 9), "tube margins")
    check(F(3, 128) < F(1, 32) and F(1, 16)+pi_hi/32 < F(1, 4),
          "codes and compression")
    check(F(8, 10)/F(5, 2) < F(1, 2), "clock bump using e > 5/2")
    for c in (2, 3, 47, 10**5, 10**27):
        eta = F(1, 128*c**4)
        eps, delta = eta/4, eta/128
        check(8*delta == eta/16 < eta/8 < eta/4 < eta/2 < eta < F(1, 16),
              "nested polar cutoffs")
        check(eps + F(1, 16) < F(1, 8), "smoothed polar neighborhood")
        err = c*eta
        for _ in range(3):
            err = c*(err+eta)
        check(err == (c**4+c**3+c**2+c)*eta and
              2*err <= F(1, 32) and F(7, 2)-2*err > 3, "two reads")
        d = max(10, (4*delta.denominator - 1).bit_length())
        check(2**d >= 4/delta and 2**(d-1) < 4/delta, "delay exponent")
    # P_j(1/x) e^(-1/x) for j derivatives of b on x>0.
    # Direct Laurent differentiation versus P_{j+1}=v^2(P_j-P'_j).
    poly, laurent = Counter({0: 1}), Counter({0: 1})
    for j in range(1, 33):
        p, l = Counter(), Counter()
        for k, v in poly.items():
            p[k+2] += v
            p[k+1] -= k*v
        for k, v in laurent.items():
            l[k-1] += k*v
            l[k-2] += v
        poly, laurent = p, l
        check({k:v for k,v in p.items() if v} ==
              {-k:v for k,v in l.items() if v} and p[2*j] == 1 and
              p[j+1] == (-1)**(j-1)*factorial(j), "flat cutoff recurrence")
    b = F(17, 32)
    check(3*b**4 == F(250563, 1048576) < F(1, 4), "common quartic rounding")
    check(F(1, 16)**4 + 2*b**4 < 3*b**4, "position and both register bounds")
    print("Geometry: tube, pole scales, read tolerance, flat step to order 32, rounding")


def cells(breaks):
    """Endpoints modulo one and one rational point in each complementary arc."""
    cuts = sorted({F(0), F(1)} | {x % 1 for x in breaks})
    return [x for a, b in zip(cuts, cuts[1:]) for x in (a, (a+b)/2)]


def step_form(x):
    # Symbolic value of sigma(x). Each interior value is an indeterminate.
    return Counter() if x <= 0 else Counter({"one" if x >= 1 else x: 1})


def observation(phase):
    total, active = Counter(), []
    for j in range(-2, 3):
        u = phase+j
        w = step_form(2*(u+F(3, 4)))
        w.subtract(step_form(2*(u-F(1, 4))))
        w = {x:c for x, c in w.items() if c}
        check(bool(w) == (abs(u) < F(3, 4)), "early support")
        if w:
            active.append(j)
        total.update(w)
    check({x:c for x,c in total.items() if c} == {"one": 1}, "telescoping")
    check(1 <= len(active) <= 2 and max(active)-min(active) <= 1, "adjacency")
    return active


CENTERS = (F(-1, 4), F(1, 4))
FLAT, READ, GUARD = F(26, 100), F(35, 100), F(40, 100)


def reads(phase):
    events = []
    for i, center in enumerate(CENTERS):
        hits = []
        for j in range(-2, 3):
            d = abs(j+phase-center)
            if d < GUARD:
                hits.append(j)
            if d < READ:
                check(d < F(35, 100) < GUARD, "read has unit guard")
                events.append((j, i, d <= FLAT))
        check(len(hits) <= 1, "guard uniqueness")
    events.sort()
    check(1 <= len(events) <= 2 and any(e[2] for e in events), "unit plateau")
    check(events[-1][0]-events[0][0] <= 1, "read separation")
    return events


def check_phases():
    wp = cells([F(i, 4) for i in (-3, -1, 1, 3)])
    rp = cells([c+s*d for c,s,d in product(CENTERS, (-1,1), (0,FLAT,READ,GUARD))])
    obs = [observation(w) for w in wp]
    evts = [reads(w) for w in rp]
    seen = set()
    for early, prep, events in product(obs, obs, evts):
        if len(events) == 2:
            seen.add((events[1][0]-events[0][0], events[0][2], events[1][2]))
        for j, channel, full in events:
            q = 167+j
            for u, p in product(early, prep):
                n, m = 85+p-(10+u), q-(85+p)
                check(n+m == q-(10+u) and m >= 1 and n >= 1, "word length")
                check(1-m+len(range(85+p+1, q)) == 0, "input after gain")
    check(seen == {(gap, x, y) for gap,x,y in product((0,1),(False,True),(False,True))
                   if x or y}, "both orders of partial and full reads")
    print("Sampling: %d x %d x %d = %d phase triples, all six two-read patterns" %
          (len(wp), len(wp), len(rp), len(wp)**2*len(rp)))


def bilinear_certificate(fn, x0, y0, expected):
    """Check all four translated coefficients of an explicitly bilinear slack."""
    c = fn(x0, y0)
    dx, dy = fn(x0+1, y0)-c, fn(x0, y0+1)-c
    mixed = fn(x0+1, y0+1)-dx-dy-c
    check((c, dx, dy, mixed) == expected and min(expected) > 0, "bilinear slack")
    for x, y in product((0, 1, 73, 10**8), repeat=2):
        check(fn(x0+x, y0+y) == c+dx*x+dy*y+mixed*x*y, "translated expansion")


def check_delays_and_series():
    check(87-8 < 100 and 60-8 < 55 and 120-83+1 <= 40, "initial stretches")
    check(40+21+30 <= 100 and 169-140 < 30 and 73-12 > 50 and 87-73+1 <= 16,
          "terminal stretches")
    bilinear_certificate(lambda n,d: 200*d*(n+1)-d*(n+40)-100,
                         1, 10, (3490, 1990, 359, 199))
    bilinear_certificate(lambda m,d: 200*d*(m+1)-(d+1)*m-2*d-56,
                         1, 10, (3913, 1989, 397, 199))
    bilinear_certificate(lambda a,j: (4*j+100)*a-16-j*(a+17)-10,
                         50, 2000, (270974, 6100, 133, 3))
    w = F(0)
    for m in range(1, 513):
        w = F(3, 2)*w+1
        check(w == 2*(F(3, 2)**m-1) <= 2**(m+1), "stall recursion")
    for n in (101, 200, 10000):
        for d in (10, 60, 110):
            check(F(5, 4)*F(2)**(d-2)*F(4)**(55-n) <= F(2)**(d-n+55),
                  "first loss to preparation")
    # Use exponents of two to avoid allocating the extremely large real gains.
    # Test H_*=2^h, L_*=2^(h(J+1)+2), an instance of the strict gain margin.
    for d, h, r, m in product((10, 75, 200), (1, 13), (1, 2, 5, 32, 1000),
                              (1, 2, 81, 200, 10**6)):
        j = 200*d
        lq = r*(j+1)*h
        lg = r*((j+1)*h+2)
        check(lq-lg < -r, "geometric ratio")
        for n in (max(1, (m+j-1)//j-1), m, j*(m+1)):
            check(m <= j*(n+1) and n <= j*(m+1), "admissible pair")
            for order in (0, 1, r):
                e = (1-m)*lg+order*(n+m+1)*h
                row = 2*lq+(m-1)*(lq-lg)
                check(e <= row and (e == row) == (n == j*(m+1) and order == r),
                      "unequal-delay jet exponent")
        check((4*j+100)*lg == r*((4*j+100)*(lg//r)), "linear in order")
    for m in (0, 1, 5, 27, 100, 512):
        partial = sum((i+1)*F(1, 2)**(i-1) for i in range(1, m+1))
        check(6-partial == F(2*m+6, 2**m), "after-row tail")
    for n, b, eps in product((1, 11, 217), (F(2), F(13, 3)), (F(1, 128), F(1, 2**44))):
        radius = eps/b**(n+1)
        check(radius*b**(n+1) == eps, "mollification error")
        for order in (1, 2, 5, 12):
            check(radius**8 / radius**(8+order) == b**(order*(n+1))/eps**order,
                  "eight-dimensional kernel scaling")
    print("Delays: bilinear slacks, stall comparison, row exponents to r=1000, tails, scales")


def check_registers():
    # Exact rational mock scalar codes of either sign. Discount cancellation
    # is coordinatewise. Old-data exponents are checked separately above.
    eps = F(1, 2**18)
    weights = ((F(1),), (F(1, 9), F(8, 9)), (F(3, 5), F(2, 5)))
    cases = 0
    for mat, n, m in product((A, AINV), (75, 81, 205), (82, 106, 219)):
        q = n+m
        for i in (0, 1):
            check(mm(power(mat, q-i), power(mat, i)) == power(mat, q),
                  "common early label")
        for alpha, beta, gain in product(weights, weights, (4, 19)):
            # A rational representative with two different smoothing errors.
            target = F(-1 if mat == AINV else 1, 64)
            result = 0
            prediction = sum(w*(target+(-1)**u*eps) for u,w in enumerate(alpha))
            check(abs(prediction-target) <= eps and abs(prediction) < F(1, 32),
                  "convex code average")
            for j in range(n, q):
                result *= gain
                check(abs(result) < F(1, 4), "identity before addition")
                if j-n < len(beta):
                    independent = 0
                    for u, weight in enumerate(alpha):
                        past, future = j-u, q-j
                        check(past+future == q-u, "common N at both preparations")
                        independent += weight*(target+(-1)**u*eps)*F(gain)**(1-future)
                    result += beta[j-n]*independent
                check(abs(result) <= F(1, 32), "intermediate sum")
            check(result == prediction and abs(result-target) <= eps,
                  "discount, gain and overlap")
            check(result/gain != prediction and result*gain != prediction, "shift sensitivity")
            cases += 1
    for gain in (2, 3, 7, 256, 10**12):
        check(F(1+256*gain**2, gain) <= 257*gain <= gain**10, "inverse at 130")
        check(F(1, gain**10)+F(1, 32) < F(1, 4), "old data margin")
    print("Registers: %d rational deliveries for both matrices, overlap and inverse bounds" % cases)


# Two independent routes to the jets at (0,0) of a toy summand in (16).
# Route 1 uses ordinary bivariate Taylor coefficients and polynomial arithmetic.
# Route 2 uses derivatives, labelled set partitions and the Leibniz rule.
ORDER = 8
IDX = tuple((i, d-i) for d in range(ORDER+1) for i in range(d+1))
ONE, T, X = {(0, 0): 1}, {(1, 0): 1}, {(0, 1): 1}


def add(a, b, sign=1):
    return {k: a.get(k, 0)+sign*b.get(k, 0) for k in a.keys() | b.keys()}


def mul(a, b):
    out = Counter()
    for (i,j), x in a.items():
        for (k,l), y in b.items():
            if i+j+k+l <= ORDER:
                out[i+k, j+l] += x*y
    return dict(out)


def taylor_window(z, scale):
    out = ONE
    scaled = {k: scale*v for k,v in z.items()}
    for _ in range(ORDER):
        out = add(ONE, mul(scaled, out))
    return out


def taylor_step(tx, inverse):
    # (t,x) -> (t+h(x), x+h(t+h(x))) for h(z)=z+z^2.
    t, x = tx
    if inverse:
        x = add(x, add(t, mul(t, t)), -1)
        t = add(t, add(x, mul(x, x)), -1)
    else:
        t = add(t, add(x, mul(x, x)))
        x = add(x, add(t, mul(t, t)))
    return t, x


def partitions(n):
    if n == 0:
        yield ()
        return
    for blocks0 in partitions(n-1):
        yield blocks0+((n-1,),)
        for k, a in enumerate(blocks0):
            yield blocks0[:k]+(a+(n-1,),)+blocks0[k+1:]


@lru_cache(None)
def types(i, j):
    counts = Counter()
    for blocks0 in partitions(i+j):
        profile = []
        for block in blocks0:
            a = sum(p < i for p in block)
            profile.append((a, len(block)-a))
        counts[tuple(sorted(profile))] += 1
    return counts


def chain(z, derivatives):
    check(z.get((0, 0), 0) == 0, "inner base point")
    result = {}
    for key in IDX:
        value = 0
        for profile, count in types(*key).items():
            term = count*derivatives[len(profile)]
            for block in profile:
                term *= z.get(block, 0)
            value += term
        result[key] = value
    return result


def leibniz(a, b):
    return {(i, j): sum(comb(i,k)*comb(j,l)*a.get((k,l), 0)*b.get((i-k,j-l), 0)
                       for k in range(i+1) for l in range(j+1))
            for i,j in IDX}


def jet_step(tx, inverse):
    dh = (0, 1, 2)+(0,)*(ORDER-2)
    t, x = tx
    if inverse:
        x = add(x, chain(t, dh), -1)
        t = add(t, chain(x, dh), -1)
    else:
        t = add(t, chain(x, dh))
        x = add(x, chain(t, dh))
    return t, x


def match(poly, jet):
    for i, j in IDX:
        check(poly.get((i, j), 0)*factorial(i)*factorial(j) == jet.get((i, j), 0),
              "mixed derivative (%d,%d)" % (i,j))


def check_jets():
    bell = (1, 1, 2, 5, 15, 52, 203, 877, 4140)
    for i, j in IDX:
        check(sum(types(i, j).values()) == bell[i+j], "Bell count")
    # Infinity-norm majorants at zero, obtained by summing magnitudes with
    # binomial multiplicities row by row. The model is polynomial, not compact.
    R = 4
    one_step = [jet_step((T, X), inv) for inv in (True, False)]
    norms = [max(sum(comb(j, i)*abs(z.get((i, j-i), 0)) for i in range(j+1))
                 for pair in one_step for z in pair) for j in range(ORDER+1)]
    check(norms[1] < R and norms[4] > 0 and norms[5:] == [0]*(ORDER-4), "one-step jets")
    M = [F(0), F(1)]
    for j in range(2, ORDER+1):
        E = 0
        for profile, count in types(j, 0).items():
            if len(profile) < 2:
                continue
            term = count*norms[len(profile)]
            for i, _ in profile:
                term *= M[i]
            E += term
        M.append(1+F(E, R**j-R))
        # Removing the spare unit gives the exact fixed point of the
        # rescaled recurrence. This detects even a small denominator error.
        sharp = M[j]-1
        check(R*sharp+E == R**j*sharp, "rescaled jet recurrence")
        check(R*M[j]+E <= R**j*M[j], "jet induction slack")
    polys, jets = {}, {}
    for inv in (True, False):
        p = d = (T, X)
        for q in range(10):
            polys[inv, q], jets[inv, q] = p, d
            for a, b in zip(p, d):
                match(a, b)
                for j in range(1, ORDER+1):
                    mass = sum(comb(j, i)*abs(b.get((i, j-i), 0)) for i in range(j+1))
                    check(mass <= M[j]*R**(q*j), "iterate majorant")
            back = taylor_step(taylor_step(p, inv), not inv)
            match(back[0], d[0])
            match(back[1], d[1])
            p, d = taylor_step(p, inv), jet_step(d, inv)
    # The three mock windows have Taylor coefficients 1. The toy code has
    # coefficient 2^((n+m)j) at order j. All four factors depend on the data.
    pairs = ((1, 1), (1, 9), (9, 1), (2, 6), (7, 3), (5, 5), (4, 8))
    for n, m in pairs:
        scale = 2**(n+m)
        p, d = ONE, ONE
        for u, v, b in ((T,T,1),
                        (polys[True,n][0], jets[True,n][0], 1),
                        (polys[False,m][0], jets[False,m][0], 1),
                        (polys[True,n][1], jets[True,n][1], scale)):
            p = mul(p, taylor_window(u, b))
            d = leibniz(d, chain(v, [factorial(i)*b**i for i in range(ORDER+1)]))
        match(p, d)
        check(d[1,1] != 0 and d[3,5] != 0, "mixed dependence")
    print("Jets: Taylor and partition calculations agree for %d coefficients through order %d" %
          (len(pairs)*len(IDX), ORDER))


def main():
    check(sys.version_info >= (3, 8), "Use Python 3.8 or newer")
    check_homology()
    check_geometry()
    check_phases()
    check_delays_and_series()
    check_registers()
    check_jets()
    print("PASS (finite arithmetic checks only)")


if __name__ == "__main__":
    main()
