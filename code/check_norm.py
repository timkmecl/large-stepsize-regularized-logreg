"""Lemma 8(a)-(c) (potential outside the stable set, Section 4) along random d = 3 trajectories from w0 = 0:
    Z_t = |w_t - (2 eta/gamma) e1|^2 <= 201 eta^2/gamma^2  and  |w_t| <= 17 eta/gamma
for t <= T <= tau = first t with P(w_t) <= theta0 = gamma^2/16 (gamma is the margin of the
fixed direction e1). From w0 = 0 the potential starts at Z_0 = 4 eta^2/gamma^2 <= 196 eta^2/gamma^2,
so t_0 = 0 in Lemma 8. rho is drawn up to 1/(2T).

Usage: python check_norm.py [trials]   (paper: 2000)
"""
import sys
import numpy as np
from scipy.special import expit

trials = int(sys.argv[1]) if len(sys.argv) > 1 else 400
rng = np.random.default_rng(2)
worst_Z = worst_norm = 0.0
tested = 0
while tested < trials:
    n = int(rng.integers(3, 9))
    Z = rng.standard_normal((n, 3))
    Z[:, 0] = np.abs(Z[:, 0]) * rng.uniform(0.05, 0.6) + 0.02
    Z /= np.maximum(1, np.linalg.norm(Z, axis=1, keepdims=True))
    g = Z[:, 0].min()                      # e1 separates with margin g
    th0 = g ** 2 / 16
    eta = 10 ** rng.uniform(1.5, 6)
    if eta < 2 * np.log(eta / th0):
        continue
    T = int(rng.integers(10, 3000))
    rho = rng.uniform(0, 0.5 / T)
    w = np.zeros(3)
    e1 = np.eye(3)[0]
    for t in range(T):
        s = expit(-(Z @ w)); P = eta * s.mean()
        if P <= th0:
            break
        w = (1 - rho) * w + eta * (s @ Z) / n
        worst_norm = max(worst_norm, np.linalg.norm(w) / (17 * eta / g))
        worst_Z = max(worst_Z, np.sum((w - 2 * eta / g * e1) ** 2) / (201 * eta ** 2 / g ** 2))
    tested += 1
print(f"trajectories {tested}   max Z/(201 eta^2/gamma^2) = {worst_Z:.4f}   max |w|/(17 eta/gamma) = {worst_norm:.4f}")
