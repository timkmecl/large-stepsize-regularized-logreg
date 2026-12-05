"""Check of Steps 6-7 of Lemma 9 (Section 5): along 2-D GD trajectories, every
jump between the wedges W+ = {b >= gamma a/2} and W- = {b <= -gamma a/2}
satisfies
    a+ >= (1-rho)(1+gamma^2) a     and     a+ <= 2 eta / gamma,
where a is the coordinate along the max-margin direction.

Usage: python check_lemma_d.py [num_trajectories]   (paper: 400)
"""
import sys
import numpy as np
from common import random_separable, rotate_to_margin, gd_step, svm

trajs = int(sys.argv[1]) if len(sys.argv) > 1 else 100
rng = np.random.default_rng(5)
jumps = growth_viol = cap_viol = 0
done = 0
while done < trajs:
    n = rng.integers(2, 8)
    Z = random_separable(rng, n, 2, max_angle=1.45)
    if not svm(Z)[3]:
        continue
    Z, gam = rotate_to_margin(Z)
    lam = 10 ** rng.uniform(-9, -4)
    eta = 10 ** rng.uniform(0, np.log10(1 / lam))
    rho = eta * lam
    if rho > 0.5:
        continue
    done += 1
    w = rng.standard_normal(2) * 10 ** rng.uniform(0, 6)
    for _ in range(3000):
        wn = gd_step(Z, lam, eta, w)
        (a, b), (an, bn) = w, wn
        if a > 0 and an > 0 and ((b >= gam * a / 2 and bn <= -gam * an / 2) or
                                 (b <= -gam * a / 2 and bn >= gam * an / 2)):
            jumps += 1
            growth_viol += an < (1 - rho) * (1 + gam ** 2) * a * (1 - 1e-12)
            cap_viol += an > 2 * eta / gam * (1 + 1e-12)
        w = wn
print(f"{done} trajectories, {jumps} wedge jumps")
print(f"growth violations: {growth_viol}, cap violations: {cap_viol}")
