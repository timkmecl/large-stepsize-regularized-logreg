"""Stress test of Lemma 6 (Section 4): with theta0 = (gamma^2/16) min{1, eta/n} and
the largest shrinkage rho allowed by (K1)-(K2), i.e. rho*ln(2 eta/theta0) <= 2c with
c = gamma^2 theta0/16, check for random points w with P(w) = eta*G(w) <= theta0 that
  (i)  P(w+) <= theta0                      (invariance)
  (ii) F(w+) <= F(w) - (eta/2)|grad F(w)|^2 (descent)
in dimensions d = 2..5.

Usage: python check_lemma_c.py [trials]   (paper: 150000)
"""
import sys
import numpy as np
from scipy.special import expit

trials = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
rng = np.random.default_rng(1)
s = lambda m: expit(-m)
bad_inv = bad_desc = tested = 0
worst = 0.0
for _ in range(trials):
    d = rng.integers(2, 6)
    n = rng.integers(1, 8)
    Z = rng.standard_normal((n, d))
    Z[:, 0] = 0
    Z[:, 1:] /= np.linalg.norm(Z[:, 1:], axis=1, keepdims=True)
    Z[:, 1:] *= rng.uniform(0, 1, (n, 1))
    Z[:, 0] = np.sqrt(np.maximum(0, 1 - np.sum(Z[:, 1:] ** 2, 1))) * rng.uniform(0.3, 1, n)
    Z[:, 0] = np.maximum(Z[:, 0], 0.02)
    Z /= np.maximum(1, np.linalg.norm(Z, axis=1, keepdims=True))
    g = Z[:, 0].min()  # e1 separates with margin g
    eta = 10 ** rng.uniform(0, 8)
    th0 = (g ** 2 / 16) * min(1, eta / n)
    c = g ** 2 * th0 / 16
    rho = min(2 * c / np.log(2 * eta / th0), 0.5) * rng.uniform(0.5, 1)
    lam = rho / eta
    e1 = np.eye(d)[0]
    w = rng.standard_normal(d) * 10 ** rng.uniform(0, 4)
    w[0] = abs(w[0])
    target = th0 * rng.uniform(0.3, 1)
    lo, hi = -1e7, 1e7
    for _ in range(200):  # move along e1 until P(w) = target
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if eta * s(Z @ (w + mid * e1)).mean() > target else (lo, mid)
    w = w + hi * e1
    P = eta * s(Z @ w).mean()
    if not (0 < P <= th0):
        continue
    tested += 1
    grad = -(s(Z @ w)[:, None] * Z).mean(0) + lam * w
    wn = w - eta * grad
    F = lambda u: np.mean(np.logaddexp(0, -(Z @ u))) + lam / 2 * u @ u
    Pn = eta * s(Z @ wn).mean()
    worst = max(worst, Pn / th0)
    bad_inv += Pn > th0 * (1 + 1e-9)
    bad_desc += F(wn) > F(w) - (eta / 2) * grad @ grad + 1e-12 * abs(F(w))
print(f"tested {tested} points with P <= theta0")
print(f"invariance violations: {bad_inv}, descent violations: {bad_desc}, max P(w+)/theta0 = {worst:.4f}")
