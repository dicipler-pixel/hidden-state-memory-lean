# SCRIPT: HIDDEN-STATE-NUMERIC-01
"""Checks the memory equation without Lean. A random joint evolution is computed directly, and the
true rate of change of the visible part is compared with the right-hand side of the equation. If a
sign, an order or a term of the equation were wrong the two would disagree; three wrong versions are
run beside it and must disagree."""
import numpy as np
from scipy.linalg import expm
rng = np.random.default_rng(5)
m, n = 2, 3; N = m * n
def rnd(k): return rng.normal(size=(k, k)) + 1j * rng.normal(size=(k, k))
A = rnd(N); H = A + A.conj().T
B = rnd(N); r0 = B @ B.conj().T; r0 /= np.trace(r0)          # correlated start
tau = rnd(n); tau /= np.trace(tau)                            # any trace-one reference
def tr(X): return np.einsum('ikjk->ij', X.reshape(m, n, m, n))
def mat(f, d): return np.array([f(e.reshape(d, d)).ravel() for e in np.eye(d * d)]).T
R = mat(tr, N); J = mat(lambda s: np.kron(s, tau), m)
L = mat(lambda X: -1j * (H @ X - X @ H), N); Q = np.eye(N * N) - J @ R; D = Q @ L @ Q
v0 = r0.ravel(); t = 0.7
sol = lambda s: expm(s * L) @ v0
x, w = np.polynomial.legendre.leggauss(60); s = t * (x + 1) / 2; w = w * t / 2
inst = R @ L @ J @ R @ sol(t); src = R @ L @ Q @ expm(t * D) @ Q @ v0
mem = sum(wi * (R @ L @ Q @ expm((t - si) * D) @ Q @ L @ J @ R @ sol(si)) for si, wi in zip(s, w))
bad = sum(wi * (R @ L @ Q @ expm(si * D) @ Q @ L @ J @ R @ sol(si)) for si, wi in zip(s, w))
true = R @ L @ sol(t); e = lambda r: float(np.abs(r - true).max())
print('equation error        ', e(inst + src + mem))
print('without the source    ', e(inst + mem))
print('memory sign flipped   ', e(inst + src - mem))
print('memory order reversed ', e(inst + src + bad))
assert e(inst + src + mem) < 1e-9 and min(e(inst + mem), e(inst + src - mem), e(inst + src + bad)) > 1e-2


# When is the visible present enough? Two density matrices with the same visible part are evolved.
# Without coupling their visible parts must stay equal; with a small coupling they must split.
def herm(k): A = rnd(k); return A + A.conj().T
def split(H):
    worst = 0
    for _ in range(50):
        v = herm(N); v -= np.kron(tr(v), np.eye(n) / n)
        p = (v + np.eye(N)) @ (v + np.eye(N)); q = (v - np.eye(N)) @ (v - np.eye(N))
        assert np.allclose(tr(p), tr(q))
        U = expm(-0.7j * H)
        worst = max(worst, float(np.abs(tr(U @ (p - q) @ U.conj().T)).max() / np.trace(p).real))
    return worst
free = np.kron(herm(m), np.eye(n)) + np.kron(np.eye(m), herm(n)); link = np.kron(herm(m), herm(n))
print('split, no coupling    ', split(free)); print('split, coupling 0.001 ', split(free + 1e-3 * link))
assert split(free) < 1e-12 and split(free + 1e-3 * link) > 1e-5
