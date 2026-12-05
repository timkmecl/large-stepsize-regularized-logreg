"""Checks of Section 7 (rank-r entry from w0 = 0) along random rank-3 trajectories.

For regularized GD from w0 = 0 with c = eta*lam*ln(1/lam) in {c0, 10 c0, 100 c0},
c0 = gamma^4/256, and tau = first t with P(w_t) <= theta0 = gamma^2/16, we check
  norm:      max_{t<=tau} |w_t| <= 17 eta/gamma   (Lemma 8),
  blocks:    at each block start s (Lemma 12), the set G is proper and nonempty and all alpha_i > 0,
and we count returns and large steps, and compare tau with the unregularized entry time
and with 1 + ln B.

Usage: python check_d3_blocks.py [datasets]   (paper: 300)
"""
import sys
import numpy as np
from scipy.special import expit
from scipy.optimize import brentq
from common import svm

ndata = int(sys.argv[1]) if len(sys.argv) > 1 else 40
rng = np.random.default_rng(8)


def trajectory(Z, e1, gam, eta, lam, tmax):
    n = len(Z); B = eta / n; rho = eta * lam; th0 = gam ** 2 / 16
    w = np.zeros(3); W = [w]; S = []
    for t in range(tmax):
        s = expit(-(Z @ w)); S.append(s)
        if eta * s.mean() <= th0:
            return t, np.array(W), np.array(S)
        w = (1 - rho) * w + eta * (s @ Z) / n
        W.append(w)
    return None, np.array(W), np.array(S)


def blocks(Z, e1, gam, eta, W, S, tau):
    """WWT block decomposition of [0, tau); returns (N_large, N_return, ok_flags)."""
    n = len(Z); B = eta / n
    lam_ = B * S[:tau]
    small = (lam_ < B / 4).all(axis=1)
    n_large = int((~small).sum()); n_ret = 0; ok = True
    t = 0
    while t < tau:
        if not small[t]:
            t += 1; continue
        b = t
        while b < tau and small[b]:
            b += 1
        s = t
        while s < b:                                    # blocks inside [t, b)
            R = np.linalg.norm(W[s]); u = W[s] / R
            P = np.eye(3) - np.outer(u, u)
            G = (Z @ P) @ (P @ e1) >= gam / 2
            alpha = Z @ u
            out = ~G
            ok &= bool(G.any() and out.any() and (alpha > 0).all())
            sig = s + 1
            while sig < b and ((Z[out] @ W[sig]) > 8 * np.log(B)).all():
                sig += 1
            if sig < b:
                n_ret += 1
            s = sig
        t = b
    return n_large, n_ret, ok


rows = []
while len(rows) < ndata:
    n = int(rng.integers(3, 8))
    Z = rng.standard_normal((n, 3)); Z[:, 0] = np.abs(Z[:, 0]) + 0.6
    Z /= np.linalg.norm(Z, axis=1, keepdims=True) * rng.uniform(1, 1.5, (n, 1))
    e1, gam, _, _ = svm(Z)
    if gam < 0.25 or np.linalg.matrix_rank(Z) < 3:
        continue
    eta = 10 ** rng.uniform(4, 8)
    B = eta / n
    if 8 * np.log(B) > eta * gam ** 2 / 16:
        continue
    c0 = gam ** 4 / 256
    tu, _, _ = trajectory(Z, e1, gam, eta, 0.0, 400_000)
    for k in (1, 10, 100):
        c = k * c0
        lam = np.exp(brentq(lambda y: eta * np.exp(y) * (-y) - c, -700, -1))
        rho = eta * lam
        tau, W, S = trajectory(Z, e1, gam, eta, lam, 400_000)
        if tau is None:
            rows.append((k, None)); continue
        wmax = np.linalg.norm(W[:tau + 1], axis=1).max() / (17 * eta / gam)
        nl, nr, ok = blocks(Z, e1, gam, eta, W, S, tau)
        rows.append((k, dict(tau=tau, tu=tu, rt=rho * tau, wmax=wmax,
                             nl=nl, nr=nr, ok=ok,
                             logB=tau / (1 + np.log(B)))))

for k in (1, 10, 100):
    R = [r for kk, r in rows if kk == k]
    good = [r for r in R if r is not None]
    print(f"c = {k:>3} c0: {len(good)}/{len(R)} runs entered P <= theta0 within 4e5 steps")
    if not good:
        continue
    f = lambda key: max(r[key] for r in good)
    print(f"  max |w|/(17eta/gamma) {f('wmax'):.3f}   max rho*tau {f('rt'):.1e}")
    print(f"  max large steps {f('nl')}   total returns {sum(r['nr'] for r in good)}   block checks all ok: {all(r['ok'] for r in good)}")
    rel = [abs(r['tau'] - r['tu']) / r['tu'] for r in good if r['tu']]
    print(f"  max |tau - tau_unreg|/tau_unreg {max(rel):.3f}   max tau/(1+ln B) {f('logB'):.1f}")
