# SCRIPT: HIDDEN-STATE-RANK-01
"""Exact check of the memory-rank bridge without Lean. The rank of the signed table is computed from
the readings alone; the number of hidden directions that can return is computed from the reader b
and the keep block d alone (it never looks at c). If the bridge were wrong the two would differ.
Arithmetic is exact over the Gaussian rationals. Then the claim is attacked outside its hypotheses."""
import random
from fractions import Fraction as Q
class Z:
    __slots__ = ('r', 'i')
    def __init__(s, r, i=0): s.r, s.i = Q(r), Q(i)
    def __add__(s, o): return Z(s.r + o.r, s.i + o.i)
    def __sub__(s, o): return Z(s.r - o.r, s.i - o.i)
    def __mul__(s, o): return Z(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)
    def __truediv__(s, o):
        n = o.r * o.r + o.i * o.i; return s * Z(o.r / n, -o.i / n)
    def __neg__(s): return Z(-s.r, -s.i)
    def conj(s): return Z(s.r, -s.i)
    def zero(s): return s.r == 0 and s.i == 0
def mul(A, B): return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Z(0)) for j in range(len(B[0]))] for i in range(len(A))]
def dag(A): return [[A[i][j].conj() for i in range(len(A))] for j in range(len(A[0]))]
def neg(A): return [[-x for x in r] for r in A]
def rank(M):
    M = [r[:] for r in M]; k = 0
    for j in range(len(M[0])):
        p = next((i for i in range(k, len(M)) if not M[i][j].zero()), None)
        if p is None: continue
        M[k], M[p] = M[p], M[k]
        for i in range(k + 1, len(M)):
            if not M[i][j].zero():
                f = M[i][j] / M[k][j]; M[i] = [x - f * y for x, y in zip(M[i], M[k])]
        k += 1
        if k == len(M): break
    return k
def readings(b, d, c, m):
    out, X = [], c
    for _ in range(m): out.append(mul(b, X)); X = mul(d, X)
    return out
def table(b, d, c, signed=True):
    n, v = len(d), len(b); K = readings(b, d, c, 2 * n - 1)
    return [[(Z((-1) ** (i + 1)) if signed else Z(1)) * K[i + j][a][e] for j in range(n) for e in range(v)] for i in range(n) for a in range(v)]
def returning(b, d):
    rows, X = [], b
    for _ in d: rows += X; X = mul(X, d)
    return rank(rows)
R = random.Random(2912)
g = lambda: Z(R.randint(-2, 2), R.randint(-2, 2))
def skew(n):
    A = [[g() if R.random() < .55 else Z(0) for _ in range(n)] for _ in range(n)]; B = dag(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]
hist, cases = {}, 0
for n in range(1, 6):
    for v in (1, 2):
        for _ in range(40):
            d = skew(n); c = [[g() if R.random() < .6 else Z(0) for _ in range(v)] for _ in range(n)]; b = neg(dag(c))
            k = rank(table(b, d, c)); assert k == returning(b, d); hist[k] = hist.get(k, 0) + 1; cases += 1
print('reciprocal cases', cases, 'all equal; ranks', dict(sorted(hist.items())))
bad = neg_ = 0
for _ in range(200):
    n = 3; d = [[g() for _ in range(n)] for _ in range(n)]; c = [[g() if R.random() < .4 else Z(0)] for _ in range(n)]; b = [[g() if R.random() < .4 else Z(0) for _ in range(n)]]
    T = table(b, d, c); bad += rank(T) != returning(b, d); neg_ += any(T[i][i].i != 0 or T[i][i].r < 0 for i in range(n))
print('non-reciprocal cases 200: count wrong in', bad, '; signed test already fails on the diagonal in', neg_)
assert bad and neg_
I = Z(0, 1); u = Z(Q(3, 5), Q(4, 5))
def ring(N, z):   # N places, links 1 with the whole twist z put on the last link, keep = -i * links
    A = [[Z(0)] * N for _ in range(N)]
    for k in range(N):
        w = z if k == N - 1 else Z(1); A[(k + 1) % N][k] = A[(k + 1) % N][k] + w; A[k][(k + 1) % N] = A[k][(k + 1) % N] + w.conj()
    return [[-I * x for x in r] for r in A]
for N in (3, 4, 5, 6, 7):
    c = [[Z(int(k == 0))] for k in range(N)]
    print('ring', N, {t: rank(table(neg(dag(c)), ring(N, z), c)) for t, z in (('no twist', Z(1)), ('half turn', Z(-1)), ('quarter', I), ('3-4-5', u))})
c = [[Z(1)], [Z(0)], [Z(0)]]; e, t = Z(2), Z(1)
for name, z in (('z=1', Z(1)), ('z=3-4-5', u), ('z=i', I)):
    P = [[e, t * z, t * z.conj()], [t * z.conj(), e, t * z], [t * z, t * z.conj(), e]]
    K = readings(dag(c), P, c, 4); print('triangle', name, 'readings', [str(k[0][0].r) for k in K], 'rank', rank(table(neg(dag(c)), [[-I * x for x in r] for r in P], c)))
