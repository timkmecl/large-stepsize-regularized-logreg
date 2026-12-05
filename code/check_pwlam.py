"""Where the minimizer sits relative to the stable set at eta = eta_crit/4.

For the dataset of Table 2 (seed 21) and two further random datasets, prints
P(w_lambda)/theta_0, gamma^2 P(w_lambda)/c, and whether GD from zero is inside
{P <= theta_0} at any time and during the last 1000 of 20000 steps.

Usage: python check_pwlam.py
"""
import warnings
import numpy as np
from common import minimizer, gd_step, svm

warnings.filterwarnings("ignore", category=RuntimeWarning)  # exp overflow in G is harmless


def dataset(seed):
    rng = np.random.default_rng(seed)
    while True:  # same draw as rate_table.py for seed 21
        n = rng.integers(3, 6)
        ang = rng.uniform(-1.2, 1.2, n)
        r = rng.uniform(0.3, 1, n)
        Z = np.c_[r * np.cos(ang), r * np.sin(ang)]
        if svm(Z)[3]:
            return Z


def P(Z, eta, w):
    return eta * np.mean(1 / (1 + np.exp(Z @ w)))


for seed in [21, 3, 7]:
    Z = dataset(seed)
    n, gamma = len(Z), svm(Z)[1]
    for k in [4, 6, 8]:
        lam = 10.0 ** -k
        L = np.log(1 / lam)
        eta = 1 / (4 * lam * L)
        c = eta * lam * L
        theta0 = gamma ** 2 / 16 * min(1, eta / n)
        Pw = P(Z, eta, minimizer(Z, lam))
        x, inside = np.zeros(2), []
        for _ in range(20000):
            inside.append(P(Z, eta, x) <= theta0)
            x = gd_step(Z, lam, eta, x)
        print(f"seed {seed:2d}  n={n}  gamma={gamma:.3f}  lambda=1e-{k}:  "
              f"P(w_lam)/theta0={Pw / theta0:6.1f}  gamma^2 P(w_lam)/c={Pw * gamma ** 2 / c:.3f}  "
              f"ever inside={any(inside)}  inside in last 1000={np.mean(inside[-1000:]):.2f}")
