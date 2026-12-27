"""Integer checks for positivity.tex, using the Python 3.11 standard library."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
from random import Random


def determinant(A):
    """Fraction-free elimination with a row pivot."""
    sign, prev = 1, 1
    for m in range(len(A)-1):
        if not A[m][m]:
            k = next((i for i in range(m+1, len(A)) if A[i][m]), None)
            if k is None:
                return 0
            A[m], A[k] = A[k], A[m]
            sign = -sign
        pivot = A[m][m]
        for i in range(m+1, len(A)):
            for j in range(m+1, len(A)):
                value = pivot*A[i][j] - A[i][m]*A[m][j]
                assert value % prev == 0
                A[i][j] = value//prev
        prev = pivot
    return sign*A[-1][-1]


def disc(a):
    """Discriminant of a polynomial in ascending degree, by the resultant."""
    n = len(a)-1
    assert a[n]
    rows = []
    for p, count in [(a, n-1), ([i*a[i] for i in range(1, n+1)], n)]:
        for j in range(count):
            rows.append([0]*j + p[::-1] + [0]*(count-1-j))
    res = determinant(rows)
    assert res % a[n] == 0
    return (-1)**comb(n, 2)*res//a[n]


def paired(q, m):
    d = len(m)//2
    columns = []
    for j in range(d):
        for h in (0, 1):
            c = [comb(d, k)*q**(m[2*j+h]*k) for k in range(d+1)]
            columns.append([0]*j+c+[0]*(d-j-1))
    return determinant(columns)


def value(d, q):
    n = d+1
    p = [comb(n, i)*q**comb(i, 2) for i in range(n+1)]
    v = disc(p)
    m = [j-h for j in range(d, 0, -1) for h in (0, 1)]
    assert v == n**n * paired(q, m)
    u, rem = divmod(v, n**n * q**(2*comb(n, 3)) * (1-q)**comb(n, 2))
    assert rem == 0
    return u


def interpolate(d):
    """Recover the monic P_d from discriminants at q >= 2."""
    k = comb(d+1, 3)
    v = [value(d, j+2) for j in range(k+1)]
    out = [0]*(k+1)
    b = [1]
    for t in range(k+1):
        c, r = divmod(v[0], factorial(t))
        assert not r
        for j, u in enumerate(b):
            out[j] += c*u
        v = [y-x for x, y in zip(v, v[1:])]
        b = [x-(t+2)*y for x, y in zip([0]+b, b+[0])]
    assert out[-1] == 1 and min(out) > 0
    assert sum(out) == prod(i**i for i in range(1, d+1))
    assert sum((-2)**i*c for i, c in enumerate(out)) == value(d, -2)
    return out


def lower(r, s):
    return s - (s+r-1)//r


def child(r, s):
    return s - s//r


@lru_cache(maxsize=100000)
def odd(a, b):
    r = len(a)-1
    if not r:
        assert a == (0,)
        return {0: 1}
    out = Counter()
    limits = [lower(r+1, v) for v in b]
    assert all(a[i+1] <= limits[i] <= a[i] for i in range(r))
    for s in product(*(range(a[i+1], a[i]) for i in range(r))):
        e = a[r] + sum(b[i]-1-t if t < limits[i] else t//r
                       for i, t in enumerate(s))
        z = tuple(child(r, t) for t in s)
        if any(x == y for x, y in zip(z, z[1:])):
            continue
        for j, c in odd(z, a[1:-1]).items():
            out[j+e] += c
    return out


def arrays(m):
    d = len(m)//2
    b = tuple(d*m[2*i] for i in range(1, d))
    out = Counter()
    ranges = [range(d*m[2*i+1], d*m[2*i]) for i in range(d)]
    for s in product(*ranges):
        e = sum(t//d for t in s)
        a = tuple(child(d, t) for t in s)
        for j, c in odd(a, b).items():
            out[j+e] += c
    return out


def support(m, a):
    """Compare both endpoints and verify every intermediate weight."""
    d = len(m)//2
    lo = sum(i*m[2*i]+(i+1)*m[2*i+1] for i in range(d))
    hi = d*sum(m[::2])-comb(d+1, 2)
    lead = 1
    for i in range(1, d):
        lead *= (comb(d, i)**2 - (comb(d, i-1)*comb(d, i+1)
                  if m[2*i-1] == m[2*i] else 0))
    assert a[lo] == lead and a[hi] == 1
    assert set(a) == set(range(lo, hi+1)) and min(a.values()) > 0


def check_pairs(m):
    a = arrays(m)
    support(m, a)
    for q in (-4, -1, 2, 5):
        assert paired(q, m) == (1-q)**comb(len(m)//2+1, 2)*sum(
            c*q**i for i, c in a.items())


def unit_paths(d):
    """Check the support argument on the full graph for the Sokal input."""
    vertices = {}

    def fill(r, intervals, row, b, path, weight):
        if not r:
            assert path not in vertices
            vertices[path] = weight
            return
        for s in product(*intervals):
            if r == d:
                e = sum(t//r for t in s)
            else:
                e = sum(max(t//r, v-1-t) for t, v in zip(s, b))
            a = tuple(child(r, t) for t in s)
            sub = [range(y, x) for x, y in zip(a, a[1:])]
            fill(r-1, sub, a, row[1:r], path+s, weight+e+a[-1])

    start = [range(d*(d-i-1), d*(d-i)) for i in range(d)]
    fill(d, start, tuple(d*(d-i) for i in range(d)), (), (), 0)
    assert len(vertices) == prod(i**i for i in range(1, d+1))
    m = [j-h for j in range(d, 0, -1) for h in (0, 1)]
    assert dict(Counter(vertices.values())) == dict(arrays(m))
    stack = [next(iter(vertices))]
    seen = set(stack)
    edges = 0
    while stack:
        v = stack.pop()
        for i, u in enumerate(v):
            for new in (u+1, u-1):
                w = v[:i]+(new,)+v[i+1:]
                if w in vertices:
                    assert abs(vertices[v]-vertices[w]) <= 1
                    edges += new > u
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
    assert len(seen) == len(vertices)
    print("d", d, "connected array graph", len(seen), "vertices", edges, "edges")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    prev = None
    for d in range(1, 12):
        p = interpolate(d)
        if prev is not None:
            for j, c in enumerate(p):
                e = j-comb(d, 2)
                assert c >= (prev[j] if j < len(prev) else 0) + (
                             prev[e] if e >= 0 else 0)
        prev = p
        print("d", d, "coefficients", len(p), "P(1)", sum(p))
        if d <= 5:
            m = [j-h for j in range(d, 0, -1) for h in (0, 1)]
            a = arrays(m)
            support(m, a)
            assert dict(a) == {i+2*comb(d+1, 3): c for i, c in enumerate(p)}
            print("  array identity passed")
            odd.cache_clear()
    for d in range(1, 5):
        unit_paths(d)
    rng = Random(62627)
    for j in range(60):
        d = 1+j%4
        m = sorted(rng.sample(range(2*d+3), 2*d), reverse=True)
        check_pairs(m)
    for d in range(1, 5):
        for mask in range(2**(d-1)):
            m = [1, 0]
            for i in range(d-1):
                hi = m[0]+((mask >> i) & 1)
                m[0:0] = [hi+1, hi]
            check_pairs(m)
        equal = [j for j in reversed(range(d)) for _ in range(2)]
        assert not arrays(equal) and paired(3, equal) == 0
    print("300 ordered-pair evaluations passed, including every")
    print("cross-pair tie pattern through d=4. Four zero cases passed.")


if __name__ == "__main__":
    main()
