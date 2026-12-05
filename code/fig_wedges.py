"""Figure 1 of the paper: wedge switching and entry into the stable set in 2-D.

Two samples z1 = (sqrt(0.1), sqrt(0.9)) and z2 = (sqrt(0.1), -sqrt(0.9)) (margin
gamma = sqrt(0.1) along e1 = (1, 0), Gram entry -0.8), eta = 1e12 and lambda with
eta * lam * ln(1/lam) = c0 = gamma^4/256. The initialization w0 (|w0| ~ 97) is
built by inverting the regularized pair map backward from a terminal state, as
in check_d3_hard.py, so that the oscillatory phase is long. Arithmetic uses 200
digits; the orbit is unstable, and double precision does not follow it.

Top: P(w_t)/theta0, with markers for the wedge W+ = {b >= gamma a/2},
W- = {b <= -gamma a/2} or neither. Bottom: a_t = <w_t, e1> and the cap 2 eta/gamma.

Usage: python fig_wedges.py [output.pdf]   (default fig_wedges.pdf)
"""
import sys
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

mp.mp.dps = 200
s01, s09 = mp.sqrt(mp.mpf("0.1")), mp.sqrt(mp.mpf("0.9"))
v1, v2 = [s01, s09], [s01, -s09]
cpl = mp.mpf("0.8")
gam = s01
th0 = gam ** 2 / 16
c0 = gam ** 4 / 256
eta = mp.mpf(10) ** 12


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def build(eta, rho):
    """w0 whose GD orbit follows the backward orbit of the regularized pair map."""
    B = eta / 2
    h = lambda x: x / (1 + x / B)
    dh = lambda x: 1 / (1 + x / B) ** 2
    X = B ** mp.mpf("0.25")
    p = [X, X / cpl * mp.exp(-cpl * h(X))]
    while max(p) > 20:
        i = 0 if p[0] >= p[1] else 1
        j = 1 - i
        lv = mp.log(cpl * p[i])
        lu = (mp.log(p[i]) - cpl * h(mp.exp(lv)) - rho * mp.log(B)) / (1 - rho)
        for _ in range(500):
            u, v = mp.exp(lu), mp.exp(lv)
            f1 = rho * mp.log(B) + (1 - rho) * lu - h(u) + cpl * h(v) - mp.log(p[i])
            f2 = rho * mp.log(B) + (1 - rho) * lv - h(v) + cpl * h(u) - mp.log(p[j])
            a, b = 1 - rho - dh(u) * u, cpl * dh(v) * v
            c, d = cpl * dh(u) * u, 1 - rho - dh(v) * v
            det = a * d - b * c
            s1, s2 = (d * f1 - b * f2) / det, (a * f2 - c * f1) / det
            if s1 == 0 and s2 == 0:
                break
            damp = min(1, 2 / max(abs(s1), abs(s2)))
            lu, lv = lu - damp * s1, lv - damp * s2
            if max(abs(s1), abs(s2)) < mp.mpf(10) ** -150:
                break
        q = [None, None]
        q[i], q[j] = mp.exp(lu), mp.exp(lv)
        p = q
    mu = [mp.log(B / p[0]), mp.log(B / p[1])]
    w = mp.lu_solve(mp.matrix([v1, v2]), mp.matrix(mu))
    return [w[0], w[1]]


lam = mp.exp(mp.findroot(lambda y: eta * mp.exp(y) * (-y) - c0, mp.log(c0 / (eta * mp.log(eta)))))
rho = eta * lam
w = build(eta, rho)
rows = []
for t in range(60):
    m = [dot(w, z) for z in (v1, v2)]
    s = [1 / (1 + mp.exp(x)) for x in m]
    P = eta * sum(s) / 2
    rows.append((t, w[0], w[1], P))
    w = [(1 - rho) * w[k] + eta / 2 * (s[0] * v1[k] + s[1] * v2[k]) for k in range(2)]
tau = next(t for t, a, b, P in rows if P <= th0)
rows = rows[: tau + 8]

T = [r[0] for r in rows]
logP = [float(mp.log10(r[3] / th0)) for r in rows]
a_t = [float(r[1]) for r in rows]
cls = ["s" if t >= tau else "+" if b >= gam * a / 2 else "-" if b <= -gam * a / 2 else "0"
       for t, a, b, _ in rows]
YMIN = -3.0                        # post-entry values (~10^(-4e10)) are drawn at the bottom edge
logP_plot = [max(v, YMIN + 0.5) if c == "s" else v for v, c in zip(logP, cls)]

# palette: reference categorical slots 1-2 (validated), neutral gray for "neither"
BLUE, ORANGE, GRAY, INK, MUTED = "#257de0", "#f47230", "#9a9a9a", "#191919", "#666666"
plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 9,
                     "axes.edgecolor": MUTED, "axes.labelcolor": INK, "xtick.color": MUTED,
                     "ytick.color": MUTED, "axes.linewidth": 0.6})
fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(5.6, 3.9), sharex=True,
                               gridspec_kw={"height_ratios": [1.15, 1], "hspace": 0.12})
for ax in (ax1, ax2):
    ax.grid(axis="y", color="#e6e6e6", linewidth=0.5)
    ax.spines[["top", "right"]].set_visible(False)
    ax.axvline(tau, color=MUTED, linewidth=0.8, linestyle=":")

styles = {"+": dict(marker="^", color=BLUE, label=r"in $W_+$"),
          "-": dict(marker="v", color=ORANGE, label=r"in $W_-$"),
          "0": dict(marker="o", color=GRAY, label="in neither wedge"),
          "s": dict(marker="s", color=INK, label=r"$P\leq\theta_0$ (below axis range)")}
ax1.plot(T, logP_plot, color="#c8c8c8", linewidth=1.0, zorder=1)
ax2.plot(T, a_t, color="#c8c8c8", linewidth=1.0, zorder=1)
for k, st in styles.items():
    idx = [i for i, c in enumerate(cls) if c == k]
    ax1.scatter([T[i] for i in idx], [logP_plot[i] for i in idx], s=22, marker=st["marker"],
                color=st["color"], edgecolor="white", linewidth=0.6, zorder=3, label=st["label"])
    ax2.scatter([T[i] for i in idx], [a_t[i] for i in idx], s=22, marker=st["marker"],
                color=st["color"], edgecolor="white", linewidth=0.6, zorder=3)

ax1.axhline(0, color=INK, linewidth=0.8, linestyle="--")
ax1.set_ylim(YMIN, max(logP) + 1.5)
ax1.text(0, 0.4, r"$P=\theta_0$", ha="left", va="bottom", color=INK)
ax1.text(tau + 0.4, max(logP) + 1.0, r"entry, $t=\tau$", ha="left", va="top", color=MUTED)
ax1.set_ylabel(r"$\log_{10}\,P(w_t)/\theta_0$")
ax1.legend(loc="upper left", bbox_to_anchor=(0.0, 1.02), frameon=False, handletextpad=0.3,
           borderaxespad=0.2, fontsize=8)

cap = float(2 * eta / gam)
ax2.set_yscale("log")
ax2.axhline(cap, color=INK, linewidth=0.8, linestyle="--")
ax2.text(T[0], cap * 0.45, r"cap $2\eta/\gamma$", ha="left", va="top", color=INK)
ax2.set_ylabel(r"$a_t=\langle w_t,e_1\rangle$")
ax2.set_xlabel("iteration $t$")
ax2.set_ylim(min(a_t) * 0.3, cap * 4)

out = sys.argv[1] if len(sys.argv) > 1 else "fig_wedges.pdf"
fig.savefig(out, bbox_inches="tight")
fig.savefig(out.replace(".pdf", ".png"), bbox_inches="tight", dpi=200)
print("tau =", tau, " gamma =", float(gam), " rho =", float(rho), " |w0| =",
      float(mp.sqrt(dot([rows[0][1], rows[0][2]], [rows[0][1], rows[0][2]]))), "->", out)
