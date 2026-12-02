"""Iteration counts from w0 = 0 until F(w_t) - F(w_lambda) <= 1e-6 (Table 2 of the paper),
for eta = eta_crit/4 with eta_crit = 1/(lambda ln(1/lambda)), eta = 1/sqrt(lambda),
and eta = 1.

Usage: python rate_table.py [min_exponent]   (paper: 8, i.e. lambda down to 1e-8)
"""
import sys
import numpy as np
from common import objective, minimizer, gd_step, svm

kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
rng = np.random.default_rng(21)
while True:  # same draw as in the paper's Table 2
    n = rng.integers(3, 6)
    ang = rng.uniform(-1.2, 1.2, n)
    r = rng.uniform(0.3, 1, n)
    Z = np.c_[r * np.cos(ang), r * np.sin(ang)]
    if svm(Z)[3]:
        break


def steps_to(lam, eta, eps=1e-6, tmax=300_000):
    F, _, _ = objective(Z, lam)
    Fs = F(minimizer(Z, lam))
    w = np.zeros(2)
    for t in range(tmax):
        if F(w) - Fs <= eps * max(1.0, abs(Fs)):
            return t
        w = gd_step(Z, lam, eta, w)
    return None


print(f"{'lambda':>8} | {'crit/4':>7} {'/ln^2':>6} | {'1/sqrt':>7} {'*sqrt':>6} | {'eta=1':>8}")
for k in range(3, kmax + 1):
    lam = 10.0 ** -k
    L = np.log(1 / lam)
    a = steps_to(lam, 1 / (4 * lam * L), tmax=2_000_000)
    b = steps_to(lam, lam ** -0.5, tmax=2_000_000)
    c = steps_to(lam, 1.0)
    fmt = lambda x: f"{x:>8}" if x is not None else "   >3e5"
    print(f"{lam:8.0e} | {a:>7} {a / L ** 2:6.1f} | {b:>7} {b * lam ** 0.5:6.1f} | {fmt(c)}", flush=True)
