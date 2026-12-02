"""Theorem 9 (Section 7) and Lemma 6 (Section 4) from adversarial initializations: rank-3 data, ||w0|| up to
10^4 eta/gamma, stepsizes eta = c/(lambda ln(1/lambda)) with c in {100 c0, 1000 c0} and
eta = 100 c0/(lambda ln^2(1/lambda)).

Part 2 (bounded starts): from |w0| = R0 in {1, 3, 6}, with w0 = -R0 e1, -R0 sum(z)/|sum(z)| or a
random direction, checks entry and compares tau with the entry time from w0 = 0.

Usage: python check_uniform.py [seed] [datasets] [bounded_datasets]
       (paper: seed 0, 6 datasets, 200 bounded datasets; ~10 min)

For each run, track (only while P > theta0, i.e. before entry):
  - Z_t = ||w - (2eta/gamma) e1||^2 / (eta/gamma)^2 : by Lemma 6 it eventually drops to <= 196
    and then stays <= 196 + 9 rho (<= 201)
  - diagnostics, not claims of the paper: mass in each window of floor(1/(4 rho)) steps after
    the norm reduction (relative to 100 eta/gamma^2), number of large-coefficient steps per
    window (relative to 400 n/gamma^2)
  - longest run of small-coefficient steps (compared with (1+ln B)^2)
  - min over late times of a_t/eta (separator coordinate) and whether large steps occur late
"""
import sys
import numpy as np
from scipy.special import expit

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
ndata = int(sys.argv[2]) if len(sys.argv) > 2 else 6
nbounded = int(sys.argv[3]) if len(sys.argv) > 3 else 40


def margin_and_e1(Z):
    # max-margin direction via simple projected-gradient SVM dual (small n)
    from scipy.optimize import minimize
    K = Z @ Z.T
    n = len(Z)
    res = minimize(lambda b: 0.5 * b @ K @ b - b.sum(), np.full(n, .1), jac=lambda b: K @ b - 1,
                   bounds=[(0, None)] * n, method="L-BFGS-B", options={"ftol": 1e-15, "gtol": 1e-12})
    w = Z.T @ res.x
    return w / np.linalg.norm(w), 1 / np.linalg.norm(w)


out = []
for k in range(ndata):
    n = rng.integers(3, 7)
    while True:
        Z = rng.standard_normal((n, 3))
        Z[:, 0] = np.abs(Z[:, 0]) + 0.4
        Z /= np.linalg.norm(Z, axis=1, keepdims=True) * rng.uniform(1, 1.5, (n, 1))
        e1, g = margin_and_e1(Z)
        if g > 0.15 and np.linalg.matrix_rank(Z) == 3:
            break
    th0 = g * g / 16
    c0 = g ** 4 / 256
    for mode, cmult in [("crit", 100.0), ("crit", 1000.0), ("log2", 100.0)]:
        lam = 10 ** rng.uniform(-9, -6)
        Lam = np.log(1 / lam)
        c = cmult * c0
        eta = c / (lam * Lam) if mode == "crit" else c / (lam * Lam ** 2)
        if eta < 4 * n:
            continue
        rho = eta * lam
        B = eta / n
        # adversarial inits: large norm, directions = -e1, -sum z, random, orthogonal to e1
        m = 48
        dirs = rng.standard_normal((m, 3))
        dirs[0] = -e1
        dirs[1] = -Z.sum(0)
        P = np.eye(3) - np.outer(e1, e1)
        dirs[2:12] = (P @ rng.standard_normal((3, 10))).T
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        norms = (eta / g) * 10 ** rng.uniform(-2, 4, m)
        W = dirs * norms[:, None]
        U = (2 * eta / g) * e1
        Tw = int(1 / (4 * rho))
        Tmax = int(min(60 / rho, 3e6))
        alive = np.ones(m, bool)
        entered = np.full(m, -1)
        reached = np.full(m, -1)       # first time Z <= 197 (eta/gamma)^2
        Zmax_after = np.zeros(m)
        mass_win = np.zeros(m); mass_win_max = np.zeros(m); win_t = np.zeros(m, int)
        nlarge_win = np.zeros(m, int); nlarge_win_max = np.zeros(m, int)
        run = np.zeros(m, int); run_max = np.zeros(m, int)
        a_min_late = np.full(m, np.inf)
        late_large = np.zeros(m, int)  # large events after Z reached
        for t in range(Tmax):
            M = W @ Z.T
            S = expit(-M)
            Pt = eta * S.mean(1)
            newly = alive & (Pt <= th0)
            entered[newly] = t
            alive &= ~newly
            if not alive.any():
                break
            Zt = ((W - U) ** 2).sum(1) / (eta / g) ** 2
            justr = alive & (reached < 0) & (Zt <= 197)
            reached[justr] = t
            post = alive & (reached >= 0)
            Zmax_after[post] = np.maximum(Zmax_after[post], Zt[post])
            large = (S >= 0.25).any(1)
            # window bookkeeping (windows start at reached time)
            mass_win[post] += Pt[post]
            nlarge_win[post] += large[post]
            late_large[post] += large[post]
            win_t[post] += 1
            done = post & (win_t >= Tw)
            mass_win_max[done] = np.maximum(mass_win_max[done], mass_win[done])
            nlarge_win_max[done] = np.maximum(nlarge_win_max[done], nlarge_win[done])
            mass_win[done] = 0; nlarge_win[done] = 0; win_t[done] = 0
            run[post & ~large] += 1
            run[post & large] = 0
            run_max[post] = np.maximum(run_max[post], run[post])
            a = W @ e1
            a_min_late[post] = np.minimum(a_min_late[post], a[post] / eta)
            W = (1 - rho) * W + (eta / n) * S @ Z
        # partial windows
        pw = (reached >= 0)
        mass_win_max = np.maximum(mass_win_max, np.where(pw, mass_win, 0))
        ok = entered >= 0
        out.append(dict(k=k, n=n, g=g, mode=mode, cmult=cmult, lam=lam, eta=eta, rho=rho, B=B,
                        frac_entered=ok.mean(), Tmax=Tmax,
                        Zmax_after=Zmax_after[pw].max() if pw.any() else 0,
                        mass_ratio=(mass_win_max / (100 * eta / g ** 2)).max(),
                        nlarge_ratio=nlarge_win_max.max() / (400 * n / g ** 2),
                        runmax_over_log2=run_max.max() / (1 + np.log(B)) ** 2,
                        entry_after_reach_rho=((entered - reached)[ok & pw] * rho).max() if (ok & pw).any() else 0,
                        a_min_late=a_min_late[np.isfinite(a_min_late)].min() if np.isfinite(a_min_late).any() else np.nan,
                        late_large_frac=(late_large[pw] > 0).mean() if pw.any() else np.nan))
        r = out[-1]
        print(f"data{k} n={n} g={g:.3f} {mode:4s} c={cmult:g}c0 eta={eta:.3g} rho={rho:.2e} | entered {r['frac_entered']:.2f} "
              f"| Zmax {r['Zmax_after']:.1f} mass/bd {r['mass_ratio']:.3f} Nlarge/bd {r['nlarge_ratio']:.3f} "
              f"run/(1+lnB)^2 {r['runmax_over_log2']:.2f} rho*(entry-reach) {r['entry_after_reach_rho']:.3g} "
              f"min a/eta late {r['a_min_late']:.3g} late-large frac {r['late_large_frac']:.2f}", flush=True)


# ---------------- Part 2: bounded starts |w0| = R0 (formerly check_d3_init.py)
from scipy.optimize import brentq
rng2 = np.random.default_rng(11)


def traj(Z, gam, eta, lam, w0, tmax=400_000):
    n = len(Z); rho = eta * lam; th0 = gam ** 2 / 16
    w = w0.copy()
    for t in range(tmax):
        s = expit(-(Z @ w))
        if eta * s.mean() <= th0:
            return t
        w = (1 - rho) * w + eta * (s @ Z) / n
    return None


runs = entered = 0; worst_ratio = 0.0
while runs < 9 * nbounded:
    n = int(rng2.integers(3, 8))
    Z = rng2.standard_normal((n, 3)); Z[:, 0] = np.abs(Z[:, 0]) + 0.6
    Z /= np.linalg.norm(Z, axis=1, keepdims=True) * rng2.uniform(1, 1.5, (n, 1))
    e1, gam = margin_and_e1(Z)
    if gam < 0.25 or np.linalg.matrix_rank(Z) < 3:
        continue
    for R0 in (1.0, 3.0, 6.0):
        eta = 10 ** rng2.uniform(3, 9)
        e0 = np.exp(-R0)
        if not (eta >= 40 * R0 and eta * gam * e0 >= 16 * R0
                and 8 * np.log(eta / n) <= eta * gam ** 2 * e0 / 64):
            continue                     # same selection as the original script
        c = rng2.choice([1, 10, 100]) * gam ** 4 / 256
        lam = np.exp(brentq(lambda y: eta * np.exp(y) * (-y) - c, -700, -1))
        t0 = traj(Z, gam, eta, lam, np.zeros(3))
        v = rng2.standard_normal(3); v /= np.linalg.norm(v)
        sdir = Z.sum(0) / np.linalg.norm(Z.sum(0))
        for w0 in (-R0 * e1, R0 * v, -R0 * sdir):
            runs += 1
            tau = traj(Z, gam, eta, lam, w0)
            if tau is None:
                continue
            entered += 1
            if t0:
                worst_ratio = max(worst_ratio, tau / t0)
print(f"bounded starts: {runs} runs (R0 in 1,3,6; c in c0..100c0): entered {entered}, "
      f"max tau/tau(w0=0) {worst_ratio:.2f}")
