"""Randomized search for non-convergent GD trajectories at small lambda
(Section 8, "Global convergence at small lambda").

Random separable datasets in d = 2..5, lambda in [1e-8, 10^-4.5], stepsize
eta = theta * 2/lambda_max(Hessian at w_lambda) with theta in {0.5, 0.8, 0.95, 0.99},
64 initializations per dataset (zero plus 63 random points). A run counts as a
failure if it is not within 1e-6 of w_lambda at the end.

Usage: python global_search.py [seconds] [seed]   (paper: 4 seeds x 270 s)
"""
import sys
import time
import numpy as np
from common import minimizer, local_threshold, gd_step

seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 60
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 11
rng = np.random.default_rng(seed)
tested = failures = 0
t0 = time.time()
while time.time() - t0 < seconds:
    d = rng.integers(2, 6)
    n = rng.integers(2, 10)
    gam = rng.choice([0.05, 0.1, 0.3])
    bar = rng.standard_normal((n, d - 1)) * rng.uniform(0.1, 1)
    first = np.where(rng.random(n) < 0.6, gam, rng.uniform(gam, 1, n))
    first[0] = gam
    Z = np.c_[first, bar]
    Z /= np.maximum(1, np.linalg.norm(Z, axis=1))[:, None]
    lam = 10 ** rng.uniform(-8, -4.5)
    w_lam = minimizer(Z, lam)
    if not np.all(np.isfinite(w_lam)):
        continue
    theta = rng.choice([0.5, 0.8, 0.95, 0.99])
    eta = theta * local_threshold(Z, lam, w_lam)
    R = np.linalg.norm(w_lam) * rng.choice([0.5, 1, 3])
    W = np.vstack([np.zeros(d), w_lam + R * rng.standard_normal((63, d)) / np.sqrt(d)])
    T = min(int(40 / (eta * lam)) + 3000, 60000)
    for _ in range(T):
        W = gd_step(Z, lam, eta, W)
    tested += 1
    bad = ~(np.linalg.norm(W - w_lam, axis=1) < 1e-6)
    if bad.any():
        failures += 1
        print(f"FAILURE d={d} n={n} lam={lam:.2e} theta={theta} frac={bad.mean():.2f}", flush=True)
print(f"tested {tested} datasets (64 inits each), failures: {failures}")
