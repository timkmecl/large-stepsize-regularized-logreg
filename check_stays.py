"""Stay lengths in Lemma 9 (Step 5): along 2-D trajectories with eta >= n and
c = eta*lambda*ln(1/lambda) in [c0/2, c0], c0 = gamma^4/256, record the length of
every completed stay in one wedge (after the first) while P > theta0 = gamma^2/16,
and compare it with the bound K = 4n/gamma^2 + 2(1+ln 2n)/(gamma^2 theta0) + 3.
Runs whose first phase (about 1/rho steps) exceeds the step budget are reported as
not yet entered.

Usage: python check_stays.py [num_datasets] [step_budget]   (paper: 200 50000)
"""
import sys
import numpy as np
from scipy.special import expit
from common import svm, rotate_to_margin

ndata = int(sys.argv[1]) if len(sys.argv) > 1 else 60
budget = int(sys.argv[2]) if len(sys.argv) > 2 else 50000
rng = np.random.default_rng(4)
maxratio = 0.0
nstays = entered = runs = 0
for trial in range(ndata):
    n = rng.integers(2, 8)
    ang = rng.uniform(-1.45, 1.45, n)
    r = rng.uniform(0.1, 1, n)
    Z = np.c_[r * np.cos(ang), r * np.sin(ang)]
    if not svm(Z)[3]:
        continue
    Z, g = rotate_to_margin(Z)
    lam = 10 ** rng.uniform(-12, -6)
    L = np.log(1 / lam)
    eta = (g ** 4 / 256) / (lam * L) * rng.uniform(0.5, 1)
    if eta < n:
        continue
    th0 = g ** 2 / 16
    K = 4 * n / g ** 2 + 2 * (1 + np.log(2 * n)) / (g ** 2 * th0) + 3
    rho = eta * lam
    w = rng.standard_normal(2) * 10 ** rng.uniform(0, 3) if trial % 2 else np.zeros(2)
    side, length, first = None, 0, True
    runs += 1
    P = np.inf
    for t in range(budget):
        sv = expit(-(Z @ w))
        P = eta * sv.mean()
        if P <= th0:
            break
        a, b = w
        cur = 1 if (a > 0 and b >= g * a / 2) else (-1 if (a > 0 and b <= -g * a / 2) else 0)
        if cur != 0 and cur == side:
            length += 1
        else:
            if side not in (None, 0) and not first:
                nstays += 1
                maxratio = max(maxratio, length / K)
            if side not in (None, 0):
                first = False
            side, length = cur, 1
        w = (1 - rho) * w + eta * (sv[:, None] * Z).mean(0)
    entered += P <= th0
print(f"{runs} runs, {entered} entered P <= theta0 within {budget} steps")
print(f"{nstays} completed stays after the first; max length / K = {maxratio:.4f}")
