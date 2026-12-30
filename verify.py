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
    # The displayed A is symmetric. Conjugate it by integral shears so that
    # replacing the dual action by the inverse alone is detectable.
    for k in range(2, 11):
        u, v = ((1,k),(0,1)), ((1,-k),(0,1))
        mat = mm(mm(u,A),v)
        inv = mm(mm(u,AINV),v)
        # Dual basis changes by the inverse transpose.
        dual_mat = mm(mm(tuple(zip(*v)),AINV),tuple(zip(*u)))
        check(mm(tuple(zip(*mat)),dual_mat) == eye(2), "dual basis")
        check(dual_mat != inv, "detect missing transpose")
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
    # Given the surgery argument, remove exactly H1 and H13.
    sc = [() if i in (1,13) else block for i,block in enumerate(full)]
    check(len(blocks(*sc)) == 14 and sc[2] == A, "surgery action")
    check(sum((-1)**i*len(x) for i,x in enumerate(sc)) == 2, "new Euler characteristic")
    for k in range(1,17):
        check(sum((-1)**i * sum(row[l] for l, row in enumerate(power(x,k)))
                  for i,x in enumerate(sc)) == 2, "surgery Lefschetz number")
    check(1 + 7 + 2*3 == 14, "dimension")
    print("Double: total rank 16, H2 action A, (x-1)^8 (x^2-3x+1)^4")


def check_geometry():
    # pi < 22/7 and ||A^(+/-1)|| < 3. The latter follows from the quadratic.
    pi_hi = F(22, 7)
    ell = F(1, 10**6)
    check(6*(2*pi_hi)**2*9 < 3000, "second derivative of moving core")
    check(2*6*ell*1500 == 6*ell*3000 < F(16, 9), "tube margins")
    check(F(3, 128) < F(1, 32) and F(1, 16)+pi_hi/32 < F(1, 4),
          "codes and compression")
    # e^(2/3) > 1+2/3, e^(1/3) < 1/(1-1/3).
    check(F(4,5)/(1+F(2,3)) < F(1,2) and 1/(1-F(1,3)) == F(3,2),
          "clock derivative and amplitude margins")
    for c in (2, 3, 47, 10**5, 10**27):
        eta = F(1, 128*c**4)
        delta = eta/128
        check(8*delta == eta/16 < eta/8 < eta/4 < eta/2 < eta < F(1, 16),
              "nested polar cutoffs")
        check(F(7,2) - 2*c*pi_hi*eta/4 > 3, "full read from southern cap")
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


def check_delays_and_series():
    check(87-8 < 100 and 60-8 < 55 and 120-83+1 <= 40, "initial stretches")
    check(40+2*40+21+30 == 171 and 169-140 < 30 and 87-73+1 <= 16,
          "terminal stretches")
    check(38-12 == 26 and -26*10+16+2*16+171 == -41 < -10,
          "old register at a read")
    check(2*100 <= 200 and 2*55+1 <= 200, "lower strip bound")
    check(2*200+45 == 445 < 600 and 140-120 == 60-40 == 20 < 600,
          "clock lift bounds")
    check(F(5,4)/4 < 1, "first loss estimate using 2^D >= 4/delta")
    # Logarithms of gains and derivative costs, in base two.
    # Model H_* = 2^h and L_* = 2^(3h/2+10) with a strict geometric margin.
    for d, h, r, m in product((10, 75, 200), (1, 13), (1, F(3,2), 2, 32, 1000),
                              (1, 2, 81, 200, 10**6)):
        width = d+200
        lo, hi = max(1,(m-171+1)//2), (m+width)//2
        check(0 <= hi-lo <= F(width+171,2), "strip length")
        check(2*(hi+1)-width > m, "last possible past time")
        check(lo == 1 or 2*(lo-1)+171 < m, "first possible past time")
        log_l = r*(F(3*h,2)+10)
        ratio = F(3,2)*r*h-log_l
        check(ratio < -r, "geometric ratio")
        for n in (lo, (lo+hi)//2, hi):
            check(2*n-width <= m <= 2*n+171, "admissible pair")
            for order in (0, 1, r):
                cost = (1-m)*log_l+order*(n+m+1)*h
                row = log_l+r*(F(width,2)+1)*h+m*ratio
                check(cost <= row, "row majorant")
        check(2*log_l == r*(3*h+20), "growth linear in order")
    print("Delays: strip endpoints, contraction budget, selected row exponents up to order 1000")


def check_registers():
    # Test one coordinate. In the model the old part is nonzero, the gains
    # after the contraction stage are all maximal, and each code is exact.
    weights = ((F(1),), (F(1, 9), F(8, 9)), (F(3, 5), F(2, 5)))
    cases = 0
    for mat, n, m in product((A, AINV), (75, 81, 205), (82, 106, 219)):
        q = n+m
        for i in (0, 1):
            check(mm(power(mat, q-i), power(mat, i)) == power(mat, q),
                  "common early label")
        for alpha, beta, gain in product(weights, weights, (4, 19)):
            target = F(-1 if mat == AINV else 1, 64)
            c = n-16
            result = F(gain)**(-2*c-260+16)
            old = result*gain**m
            check(0 < old <= F(gain)**(-41), "residual register")
            for j in range(n, q):
                result *= gain
                check(abs(result) < F(1, 4), "identity before addition")
                if j-n < len(beta):
                    independent = 0
                    for u, weight in enumerate(alpha):
                        past, future = j-u, q-j
                        check(past+future == q-u, "common code length")
                        independent += weight*target*F(gain)**(1-future)
                    result += beta[j-n]*independent
                check(abs(result) <= F(1, 32)+old, "intermediate sum")
            check(result == target+old, "discount, gain and overlap")
            check(result/gain != target+old and result*gain != target+old,
                  "shift sensitivity")
            cases += 1
    for gain in (257, 258, 10**6, 10**12):
        check(F(1+256*gain**2, gain) <= 257*gain <= gain**2, "radial inverse")
        check(F(1, gain**10)+F(1, 32) < F(1, 4), "linear range")
    print("Registers: %d exact scalar deliveries with old data and both signs" % cases)


def check_fixed_data():
    # Input: fixed-point list, signs of the multipliers and the two
    # connections of Section 8 and the surgery description of Section 12.
    for sign in (-1,1):
        u = F(sign,2)
        check(F(1,3)-u*u/(1-u*u) == 0, "simple phase")
        slope = -2*u/(10*(1-u*u)**2)
        check(1-slope == F(45+8*sign,45), "clock multiplier")
    check(2*F(3,5)**4 < 1 and F(17,32) < F(3,5), "north surgery neighborhood")
    check((55+200*2) % 600 == 455 and (255+200*2) % 600 == 55, "clock cover")
    # Numbers of expanding directions at 0, +r_L e and -r_L e.
    indices, removed = Counter(), Counter()
    for inverse, copy, pole, late in product((0,1), range(3), (0,1), (0,1)):
        for unstable in [late]+[7+late+i+j for i,j in product((3,0,2), repeat=2)]:
            indices[14-unstable if inverse else unstable] += 1
            if not inverse and pole == 1:
                removed[unstable] += 1
    check(sum(indices.values()) == 240 and set(indices) <= set(range(15)), "fixed count")
    check(sum((-1)**i * n for i,n in indices.items()) == 0, "index cancellation")
    check(indices[1] > 0 and indices[13] > 0, "saddle dimensions")
    check(sum(removed.values()) == 60, "removed plus-north points")
    sc = indices-removed+Counter({0:1,12:1})
    check(sum(sc.values()) == 182 and sum((-1)**i*n for i,n in sc.items()) == 2,
          "post-surgery count and index sum")
    check(167-125 == 42 and 255-167 == 88, "connection times")
    check(reads(F(0)) == [(0,0,True),(0,1,True)], "simultaneous full reads")
    check(F(3,2)/4 < 1 and F(1,2)*2 == 1, "height and trigger thresholds")
    for k in range(1, 65):
        radius = F(1, 2**k)
        check(2*radius-1 <= 0 and 2*radius == F(1, 2**(k-1)), "past at 125")
    print("Fixed data: clock slopes, 240 and 182 points, index sums 0 and 2, cycle timings")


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


# One-register construction in dimension eight (Sections 13-22 and Appendix A).


def transpose(a):
    return tuple(zip(*a))


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def inv(a):
    (a, b), (c, d) = a
    assert a*d-b*c == 1
    return ((d, -b), (-c, a))


def pmul(a, b):
    p = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i+j] += x*y
    return p


def pairing_and_surgery():
    identity = ((1, 0), (0, 1))
    a = mm(((1, 1), (0, 1)), ((1, 0), (1, 1)))
    assert a == ((2, 1), (1, 1))
    assert inv(a) == ((1, -1), (-1, 2))
    change = ((1, 4), (0, 1))
    other = mm(mm(change, a), inv(change))
    assert other != transpose(other)
    for p in (a, inv(a), other):
        dual = transpose(inv(p))
        assert mm(transpose(p), dual) == identity
        assert tr(p) == tr(dual) == 3
    assert mm(transpose(other), inv(other)) != identity

    # Suspension, Kunneth, fold and duality of the double.
    angular = [1, 2, 0, 0]
    position = [1, 0]+angular[1:]
    half = [x+y for x, y in zip(position+[0], [0]+position)]+[0]*3
    double = [x+y for x, y in zip(half, half[::-1])]
    assert half == [1, 1, 2, 2, 0, 0, 0, 0, 0]
    assert double == [1, 1, 2, 2, 0, 2, 2, 1, 1]
    # Boundary of D^2 x punctured Q. In the MV map Y -> E + filling,
    # ranks on H0,H1,H6 are 1 by connectedness, the clock and the sphere.
    punctured = [1, 0, 2, 0, 0, 2, 0, 0]
    exterior = [i+j for i, j in zip([0]+punctured, punctured+[0])]
    filling = [1, 0, 0, 0, 0, 0, 1, 0, 0]
    common = [1, 1, 0, 0, 0, 0, 1, 1, 0]
    image = [1, 1, 0, 0, 0, 0, 1, 0, 0]
    ker = [x-y for x, y in zip(common, image)]
    final = [exterior[i]+filling[i]-image[i]+([0]+ker)[i]
             for i in range(9)]
    assert final == [1, 0, 2, 2, 0, 2, 2, 0, 1]
    assert [double[i]-final[i] for i in range(9)] == [0,1,0,0,0,0,0,1,0]
    assert sum(final) == 10
    # Characteristic polynomial from Newton's identities and all-power
    # cancellation checked on a long prefix, in an asymmetric basis.
    poly = [1]
    for block in [[1, -1]]*2 + [[1, -3, 1]]*4:
        poly = pmul(poly, block)
    coefs, traces = [1], [0]
    x = y = identity
    dual = transpose(inv(other))
    for n in range(1, 129):
        x, y = mm(x, other), mm(y, dual)
        assert mm(transpose(x), y) == identity
        assert tr(x) == tr(y) > 2
        t = [1, 0, tr(x), tr(x), 0, tr(y), tr(y), 0, 1]
        assert sum((-1)**j*m for j, m in enumerate(t)) == 2
        traces.append(sum(t))
        if n <= sum(final):
            val = -sum(coefs[n-j]*traces[j] for j in range(1, n+1))
            assert val % n == 0
            coefs.append(val//n)
    assert poly == coefs
    print("PASS  integral actions, asymmetric duality, surgery ranks, polynomial, 128 traces")


def scalar_checks():
    # exp(1/3) < 1/(1-1/3), exp(2/3) > 1+2/3.
    assert 1/(1-F(1, 3)) == F(3, 2)
    assert F(4, 5)/(1+F(2, 3)) < F(1, 2)
    for center in (50, 130):
        for j in (-1, 1):
            root = center+5*j
            u = F(root-center, 10)
            assert F(1, 3)-u*u/(1-u*u) == 0
            bp = -2*u/(10*(1-u*u)**2)
            assert bp == -j*F(8, 45)
            assert 1-bp == (F(37, 45) if j == -1 else F(53, 45))
    # C >= 2: all coefficients in C-2 of C^4-C^3-C^2-C are positive.
    expansion = [sum((1 if i == 4 else -1)*comb(i, j)*2**(i-j)
                     for i in range(max(1, j), 5)) for j in range(5)]
    assert min(expansion) > 0
    assert F(7, 2)-2*F(2, 128) > 3
    assert 8*F(1, 128) < F(1, 8)
    assert F(1, 16) < F(1, 8)
    assert F(1, 4)*F(1, 4) == F(1, 16)
    assert F(1, 16)+F(33, 64)**4 < F(1, 4)
    assert F(1, 2)+F(1, 64) == F(33, 64) < F(3, 5)
    assert F(3, 5)**4 < 1
    assert F(5, 16)+F(1, 16) < F(1, 2)
    # Bounds on the affine positive-radius fixed point for each extremal
    # possible transition area, including a highly asymmetric gain.
    for L in (5, 6, 19, 256, 997, 2**97):
        for avg in (F(1, 16*L), F(1)):
            y = F(1, 4)+avg/16
            radius = (y-F(5, 256*L))/(1-F(1, 16))
            assert F(1, 4) < radius < F(1, 2)
            assert L*radius > F(1, 2)
            assert y+(L*radius-F(5, 16))/(16*L) == radius

    assert 60-8+1 <= 55 and 120-83+1 <= 40
    assert 140-120+1 == 21 and 169-140 <= 30
    assert 40+2*40+21+30 == 171
    assert 2*100 <= 200+10 and 2*55+1 <= 200
    assert 167-F(3, 4)-(85+F(3, 4)) == F(161, 2)
    assert 9-81 < 0
    assert 73-12 >= 50 and 87-73+1 <= 16
    # Worst-case memory exponent is decreasing on k >= 50.
    residual = lambda k: -8*k + 16 + 2*(k+16) + 171
    assert residual(50) == -81 and residual(51)-residual(50) == -6
    assert F(1, 64)+F(1, 2**81) < F(1, 4)
    # Each derivative costs D^(2n+m), with 2n+m <= 2m+B.
    for b in (210, 211, 512, 10000):
        for m in range(1, 257):
            hi = (m+b)//2
            assert 2*hi-b <= m < 2*(hi+1)-b
            assert 2*(hi+m+1) <= 3*m+b+2
            assert 2*hi+m <= 2*m+b
            lo = max(1, (m-171+1)//2)
            assert hi-lo+1 <= 1+(b+171)//2
            tail = lambda j: F(j+b+2, 2**j)
            assert tail(m-1)-tail(m) == F(m+b, 2**m)
    # For a potential full turn use the preceding period origin as zero.
    # The additional two units allow a near-return rather than exact equality.
    assert [400*j for j in range(-2, 3) if -20 <= 400*j <= 445] == [0, 400]
    assert 445-(400-2)+1 < 55
    assert 400-2 > 200+169
    assert F(5, 4)/4 < 1
    print("PASS  caps, roots, rounding, delay margins, gain, tails, near-return barriers")


def step(t):
    """Rational proxy for the flat step. Only endpoint and partition rules enter."""
    t = max(F(0), min(F(1), t))
    return t*t*(3-2*t)


def mu(t):
    z = t-160
    if z <= 0:
        return F(0)
    if z >= 1:
        return z-F(1, 2)
    return z**3-z**4/2


def samples(phi):
    def weight(a):
        return step(2*a+F(3, 2))-step(2*a-F(1, 2))
    return [(i, weight(i+phi)) for i in (-1, 0, 1) if weight(i+phi)]


def phase(t):
    return step(2*t-F(667, 2))


def move(point, s, sign, undo=False):
    # Test with noncommuting shears on Q^3. Deliberately not a model of the
    # sphere geometry. The t and t^2 dependence distinguishes order errors.
    x, y, z = point
    if (sign == -1) ^ undo:
        z -= s*x*y
        x -= s*s*y
        y -= s*x
    else:
        y += s*x
        x += s*s*y
        z += s*x*y
    return x, y, z


def vec_add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(s, x):
    return tuple(s*a for a in x)


def transport(v, t, sign):
    return move(move(v, phase(t), sign, True), phase(t+1), sign)


def histories():
    probe = (F(2, 7), F(-3, 11), F(5, 13))
    zero = (F(0),)*3
    hist = Counter()
    for j in range(256):
        phi = F(j, 256)
        group = samples(phi)
        hist[len(group)] += 1
        assert sum(x for _, x in group) == 1
        assert max(step(2*x) for _, x in group) == 1
        if len(group) == 2:
            a, b = (167+phi+i for i, _ in group)
            assert b == a+1 and phase(a) == 0 and phase(b) == 1
        # Include a reversal wholly inside the second wait. This tests (32)
        # on a synthetic schedule using just the stated unit-speed condition.
        for i, _ in group:
            line = [k+phi for k in range(86, 131)]
            line += [130+phi-F(1, 4), 130+phi+F(1, 3)]
            line += [k+phi for k in range(131, 167+i+1)]
            tq = line[-1]
            assert 0 <= mu(tq) < 8
            exps = [1-mu(t+1)+mu(t) for t in line[:-1]]
            assert min(exps) >= 0 and max(exps) <= 1
            assert sum(exps) == len(line)-1-mu(tq)
            for sign in (-1, 1):
                v = probe
                for t in line[-5:-1]:
                    v = transport(v, t, sign)
                assert v == move(probe, phase(tq), sign)
                # In a single-read passage the noncommuting final change
                # may come after observation. Test the complete path too.
                t = tq
                while t <= F(669, 4):
                    v = transport(v, t, sign)
                    t += 1
                assert v == move(probe, F(1), sign)
    assert hist == {1:129, 2:127}
    print("PASS  256 rational phases, endpoint weights, reversal and telescoping")

    grid = [F(i, 8) for i in range(8)]
    count = 0
    for sign in (-1, 1):
        # Powers are exact rational maps. Test short and long delays with
        # independently varying phases, both signs, and every positive pair.
        vals = [probe]
        for _ in range(790):
            vals.append(move(vals[-1], F(1), sign))
        assert move(vals[1], F(1), sign, True) == probe
        assert move(move(probe, F(1, 2), sign), F(1), sign) != \
               move(move(probe, F(1), sign), F(1, 2), sign)
        assert scale(F(1, 2), vec_add(vals[0], vals[1])) != vals[0]
        for (N, M), early, prep, read in product(
                ((79, 88), (249, 518)), grid, grid, grid):
            obs, writes, reads = map(samples, (early, prep, read))
            q0 = reads[0][0]
            v = zero
            for p0, beta in writes:
                mix = zero
                for (i, alpha), (q, gamma) in product(obs, reads):
                    n, m = N+p0-i, M+q-p0
                    assert 2*n-210 <= m <= 2*n+171
                    # Sample i has code vals[1+i]. Propagate by n+m.
                    assert (1+i)+(n+m) == N+M+1+q
                    t = 167+read+q
                    wanted = move(vals[1+i+n+m], phase(t), sign, True)
                    assert m-1-mu(t) == M+q0-1-mu(167+read+q0)-p0
                    mix = vec_add(mix, scale(alpha*gamma, wanted))
                v = vec_add(v, scale(beta, mix))
            for q, _ in reads:
                assert move(v, phase(167+read+q), sign) == vals[N+M+1+q]
            count += 1
    assert count == 2048
    print("PASS  2048 nonlinear transport cases, both signs, wrong-order controls")


def fixed_points():
    # Contraction or expansion in trapping time, determined by each block.
    entries = {}
    for side, period, north, late in product((1, -1), (0, 1), (0, 1), (0, 1)):
        for clock, choices in ((45, ((0, 0),)), (125, ((0, 3), (1, 0), (-1, 2)))):
            for direction, regdim in choices:
                u = late+4*(clock == 125)+regdim
                key = side, 200*period+clock+10*late, north, direction
                entries[key] = u if side == 1 else 8-u
    assert len(entries) == 64
    assert sum((-1)**u for u in entries.values()) == 0
    south = {k:v for k,v in entries.items() if not k[2]}
    assert len(south) == 32
    # New disk x S^6 in forward time. Minus tube in inverse time.
    final = list(south.values()) + [0, 6, 8, 7]
    assert len(final) == 36
    assert [final.count(u) for u in range(9)] == [5, 6, 2, 2, 4, 2, 3, 7, 5]
    assert sum((-1)**u for u in final) == 2
    for j in (0, 1):
        assert south[(1, 55+200*j, 0, 0)] == 1
        assert south[(1, 125+200*j, 0, 0)] == 7
        assert (167+200*j+88) % 400 == (55+200*(1-j)) % 400
    assert samples(F(0)) == [(0, 1)]
    assert F(3, 2)/4 < 1 and F(1, 2)*2 == 1
    print("PASS  64 original, 32 retained, 4 new, Lefschetz sum 2, cycle timing")

    # Released second wait. At a positive fixed radius the cutoff is
    # one. A reference passage uses only the zero plateau, for either
    # register design. Count the new labels by their unstable indices.
    assert F(1, 64)+F(1, 4**81) < F(1, 16)
    assert F(1, 32)+F(1, 257**10) < F(1, 16)
    assert 16*F(1, 16)-1 == 0 and 16*F(1, 8)-1 == 1
    assert F(1, 8) < F(1, 4)
    kept = [u for key, u in south.items() if key[-1] == 0]
    assert Counter(kept) == {0: 4, 1: 4, 7: 4, 8: 4}
    for k in (1, 2, 3, 9, 32, 101):
        new = kept + [0, 6] + [8, 7]*k
        assert len(new) == 18+2*k
        assert sum((-1)**u for u in new) == 2
    assert 2*3*2*4 == 48 and 48-3*4+2 == 38
    for dim, periods in ((8, 2), (14, 3)):
        # For each period the retained south phases have unstable
        # dimensions 0, 1, dim-1, dim in trapping time, on either side.
        southern = [0, 1, dim-1, dim]*(2*periods)
        assert sum(u%2 for u in southern) == 4*periods
        for k in (1, 2, 3, 9, 32, 101):
            minus = [dim, dim-1]*k
            for plus, trace in (([0, 1], 0), ([0, dim-2], 2)):
                labels = southern + minus + plus
                assert len(labels) == 8*periods+2+2*k
                assert sum((-1)**u for u in labels) == trace
                assert len(labels) == 2*sum(u%2 for u in labels)+trace
                assert len(labels) >= 8*periods + trace
        assert 8*periods+4 == (20 if dim == 8 else 28)
    for k0 in (50, 61, 100, 10**6):
        m = 2*(k0+16)+171
        assert -2*k0-12*26+16+m == -93 < -81
    for gain in (5, 17, 256, 10**6):
        assert max(16, gain, 4) < gain**2
        assert (gain**2)**4 == gain**8
    print("PASS  release thresholds, dip, paired cycles, counts and indices in both dimensions")


def projected_forecast():
    # (43) and (46). Units of height are eta, and d uses eta/128.
    assert F(4, 4**3)/4 == F(1, 4**3)
    assert F(1, 16)*128*2**3/4**32 == F(1, 2**58)
    # Exact proxies for 2^(-2s) with 0<s<1/2, no approximation to a power.
    for j in (1, 8, 135, 1024):
        k = 58+2*j
        for w in (F(9, 16), F(7, 11), F(3, 4), F(8, 9)):
            d = F(128, 16*4**j)*w
            for clock in range(86, 121):
                d *= 2 if clock >= 118 else F(1, 4)
            assert d*2**(k-1) < F(1, 2) < d*2**k == w < 1
            assert d*2**(k+1) > 1
        # Every synthetic t_* checks the exact phase identity for (46).
        for a in range(129):
            t_star = F(125)+F(a, 128)
            for wait in range(39, 45):
                tq = t_star+wait
                if abs(tq-167) < F(3, 4):
                    m = 36+k+wait
                    assert m-1-mu(tq) == F(391, 2)+k-t_star
    assert F(1, 128)-F(1, 256) == F(1, 256)
    assert F(1, 64)+F(1, 256) == F(5, 256)
    assert F(1, 128) < F(3, 256) < F(1, 64)
    # (44) uses the terminal K on the compact core for integer powers.
    # Here move(t=1) plays that role. Negative powers test the sign.
    probe = (F(3, 10), F(1, 3), F(-4, 7))
    def power(x, n, sign):
        for _ in range(abs(n)):
            x = move(x, F(1), sign, n < 0)
        return x
    tested = 0
    for sign, offset, i in product((-1, 1), (-9, -1, 0, 1, 11, 37), range(128)):
        phi = F(i, 128)
        N = 50
        q0 = samples(phi)[0][0]
        m0 = 2*N+offset+q0
        a = m0-1-mu(167+phi+q0)
        b = move(probe, phase(167+phi+q0), sign, True)
        value = (F(0),)*3
        active = []
        for ell in range(m0-2, m0+3):
            z = ell-a-F(15, 2)
            weight = step(2*z+F(3, 2))-step(2*z-F(1, 2))
            if weight == 0:
                continue
            active.append((ell-2*N-offset, weight))
            raw = move(b, phase(167+z), sign)
            value = vec_add(value, scale(weight, power(raw, 2*N-ell, sign)))
        assert active == samples(phi)
        assert value == power(probe, 2*N-m0, sign)
        tested += 1
    assert tested == 1536
    print("PASS  1536 forecast reconstructions, shell scaling, exact exit exponents")


def main():
    check(sys.version_info >= (3, 8), "Use Python 3.8 or newer")
    check(__debug__, "Run without -O so that assertions are active")
    print("Dimension 14: two registers")
    check_homology()
    check_geometry()
    check_phases()
    check_delays_and_series()
    check_registers()
    check_fixed_data()
    check_jets()
    print("Dimension 8: one register")
    pairing_and_surgery()
    scalar_checks()
    histories()
    fixed_points()
    projected_forecast()
    print("PASS (finite arithmetic checks only)")


if __name__ == "__main__":
    main()
