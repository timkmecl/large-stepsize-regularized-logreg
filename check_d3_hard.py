"""Worst-case rank-3 instances of Wen-Wen-Teng (arXiv:2610.01459, Appendix A,
symmetric pair construction of their Figure 2), run with and without the
regularizer, in 150-digit arithmetic.

For each eta the dataset is rebuilt so that the unregularized oscillatory phase
lasts of order log(eta) steps. We report the WWT threshold time
    tau8 = first t with eta * L(w_t) <= 1/8
for unregularized GD and for regularized GD with eta*lam*ln(1/lam) = c, for
c = c0, 1e3 c0, 1e6 c0 (c0 = gamma^4/256), together with rho*tau8. For the
unregularized run we also report sigma = 1 + last t with L(w_{t+1}) > L(w_t),
the end of the oscillation (WWT's sigma_eta). With the regularizer L itself can
rise late through the shrinkage, so sigma is not reported there.
Here gamma is about 0.03, so the threshold theta0 = gamma^2/16 of Lemma 6 is
reached only after ~1/gamma^4 further monotone steps; tau8 measures the
oscillatory phase, which is where regularization could interfere.
The WWT orbit is unstable, so a perturbation of relative size rho already breaks
the tuning. We therefore also rebuild the backward orbit for the regularized
pair map and report its tau8 (column tau8r).

Usage: python check_d3_hard.py [log10_eta_max]   (paper: 20)
"""
import sys
import mpmath as mp

mp.mp.dps = 150     # 150 digits agree with 400 up to eta = 3e17; 60 do not
r = mp.mpf("0.1")
v1 = [r * mp.sqrt(mp.mpf("0.1")), r * mp.sqrt(mp.mpf("0.9"))]
v2 = [r * mp.sqrt(mp.mpf("0.1")), -r * mp.sqrt(mp.mpf("0.9"))]
cpl = mp.mpf("0.8")                    # -K_12; K_11 = K_22 = 1


def build(eta, rho=0):
    """Data (3 rows in R^3) whose GD orbit from 0 follows the WWT backward orbit.

    With rho > 0 the orbit is built for the regularized pair map
    log p+ = rho log Bh + (1 - rho) log p - K h(p), i.e. m+ = (1 - rho) m + K h(p).
    """
    B = eta / 3
    Bh = r * r * B
    h = lambda x: x / (1 + x / Bh)
    dh = lambda x: 1 / (1 + x / Bh) ** 2
    X = Bh ** mp.mpf("0.25")
    p = [X, X / cpl * mp.exp(-cpl * h(X))]          # terminal state, sample 1 dominant
    while max(p) > 20:
        i = 0 if p[0] >= p[1] else 1
        j = 1 - i
        lv = mp.log(cpl * p[i])
        lu = (mp.log(p[i]) - cpl * h(mp.exp(lv)) - rho * mp.log(Bh)) / (1 - rho)   # small root
        for _ in range(500):
            u, v = mp.exp(lu), mp.exp(lv)
            f1 = rho * mp.log(Bh) + (1 - rho) * lu - h(u) + cpl * h(v) - mp.log(p[i])
            f2 = rho * mp.log(Bh) + (1 - rho) * lv - h(v) + cpl * h(u) - mp.log(p[j])
            a, b = 1 - rho - dh(u) * u, cpl * dh(v) * v
            c, d = cpl * dh(u) * u, 1 - rho - dh(v) * v
            det = a * d - b * c
            s1, s2 = (d * f1 - b * f2) / det, (a * f2 - c * f1) / det
            if s1 == 0 and s2 == 0:
                break
            damp = min(1, 2 / max(abs(s1), abs(s2)))
            lu, lv = lu - damp * s1, lv - damp * s2
            if max(abs(s1), abs(s2)) < mp.mpf(10) ** (-40):
                break
        else:
            raise RuntimeError("backward Newton failed")
        q = [None, None]
        q[i], q[j] = mp.exp(lu), mp.exp(lv)
        p = q
    mu = [mp.log(Bh / p[0]), mp.log(Bh / p[1])]
    M = mp.matrix([v1, v2])                          # solve <v_k, uB> = 2 mu_k / B
    uB = mp.lu_solve(M, mp.matrix([2 * mu[0] / B, 2 * mu[1] / B]))
    x3 = [uB[0] - v1[0] - v2[0], uB[1] - v1[1] - v2[1], mp.mpf("0.5")]
    return [v1 + [mp.mpf(0)], v2 + [mp.mpf(0)], x3]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def run(Z, eta, lam, tmax=400):
    """Return (tau8, sigma): first t with eta*L <= 1/8, and 1 + last t with L increasing."""
    n = len(Z)
    w = [mp.mpf(0)] * 3
    rho = eta * lam
    Ls = []
    t8 = None
    for t in range(tmax):
        m = [dot(w, z) for z in Z]
        L = sum(mp.log1p(mp.exp(-mi)) for mi in m) / n
        Ls.append(L)
        if t8 is None and eta * L <= mp.mpf(1) / 8:
            t8 = t
        if t8 is not None and t > t8 + 5:
            break
        s = [1 / (1 + mp.exp(mi)) for mi in m]
        w = [(1 - rho) * w[k] + eta / n * sum(s[i] * Z[i][k] for i in range(n)) for k in range(3)]
    sigma = max([t + 1 for t in range(len(Ls) - 1) if Ls[t + 1] > Ls[t]], default=0)
    return t8, sigma


def gamma_lower(Z):
    """Margin of the fixed WWT separator (1/2, 0, sqrt(3)/2): a lower bound on gamma."""
    ws = [mp.mpf(1) / 2, 0, mp.sqrt(3) / 2]
    return min(dot(ws, z) for z in Z)


emax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
print("tau8 for the regularized run on data tuned to unregularized GD (left) and to regularized GD (right)")
print(" log10(eta/3) | gamma_lb | unreg tau8 sigma |  c/c0 : tau8 tau8r  rho*tau8")
for le in range(9, emax + 1):
    eta = 3 * mp.mpf(10) ** le
    Z = build(eta)
    assert max(mp.sqrt(dot(z, z)) for z in Z) <= 1
    gam = gamma_lower(Z)
    c0 = gam ** 4 / 256
    t8u, su = run(Z, eta, 0)
    out = f"   {le:4d}        | {float(gam):.5f} | {t8u!s:>5} {su:>5}      |"
    for k in (1, 10 ** 3, 10 ** 6):
        c = k * c0
        x = mp.findroot(lambda y: eta * mp.exp(y) * (-y) - c, mp.log(c / (eta * mp.log(eta))))
        lam = mp.exp(x)
        t8, _ = run(Z, eta, lam)                     # data tuned to unregularized GD
        Zr = build(eta, eta * lam)                   # data tuned to regularized GD
        t8r, _ = run(Zr, eta, lam)
        out += f" {k:5.0e}: {t8!s:>4} {t8r!s:>4}  {float(eta * lam * max(t8 or 0, t8r or 0)):8.1e} |"
    print(out, flush=True)
