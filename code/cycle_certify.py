"""High-precision computation of the attracting period-2 orbit at moderate lambda
(Section 8, "Limits of the local threshold at moderate lambda").

Dataset (z-vectors), lambda = 0.0028, eta = 0.9 * 2/lambda_max(Hessian F(w_lambda)).
Computes w_lambda, the 2-cycle (Newton on T^2(w) = w) and its multipliers at
60 significant digits, and shows that GD from w0 = 0 lands on the cycle.
This is a high-precision numerical computation, not an interval-arithmetic proof.

Usage: python cycle_certify.py
"""
import numpy as np
import mpmath as mp
from common import svm

mp.mp.dps = 60
Zf = [[0.05, -0.0035], [0.05, -0.1604], [0.05, -0.006],
      [0.05, 0.1126], [0.05, 0.0529], [0.7702, -0.0477]]
_, gamma, S, a3 = svm(np.array(Zf))
print(f"margin gamma = {gamma:.4f}, support set = {S.tolist()}, Assumption 3 holds: {a3}")

Z = [[mp.mpf(str(a)), mp.mpf(str(b))] for a, b in Zf]
n = len(Z)
lam = mp.mpf("0.0028")
sig = lambda m: 1 / (1 + mp.e ** m)  # sigma(-m)


def grad(w):
    g = [lam * w[0], lam * w[1]]
    for z in Z:
        s = sig(z[0] * w[0] + z[1] * w[1])
        g[0] -= s * z[0] / n
        g[1] -= s * z[1] / n
    return mp.matrix(g)


def hess(w):
    H = mp.matrix([[lam, 0], [0, lam]])
    for z in Z:
        s = sig(z[0] * w[0] + z[1] * w[1])
        d = s * (1 - s)
        for i in range(2):
            for j in range(2):
                H[i, j] += d * z[i] * z[j] / n
    return H


w = mp.matrix([6.5, 0])
for _ in range(60):
    w = w - mp.lu_solve(hess(w), grad(w))
ev = mp.eig(hess(w))[0]
eta = mp.mpf("0.9") * 2 / max(ev)
print("w_lambda =", [mp.nstr(x, 12) for x in w], " |grad| =", mp.nstr(mp.norm(grad(w)), 3))
print("eta =", mp.nstr(eta, 10), " eta*lambda =", mp.nstr(eta * lam, 6))
print("multipliers at w_lambda:", [mp.nstr(1 - eta * e, 6) for e in ev], "(|.|<1: locally stable)")

T = lambda u: u - eta * grad(u)
DT = lambda u: mp.eye(2) - eta * hess(u)
u = mp.matrix([0, 0])
for _ in range(3000):
    u = T(u)
print("GD from 0 after 3000 steps:", [mp.nstr(x, 8) for x in u],
      " distance to w_lambda:", mp.nstr(mp.norm(u - w), 6))
for _ in range(40):
    r = T(T(u)) - u
    J = DT(T(u)) * DT(u) - mp.eye(2)
    u = u - mp.lu_solve(J, r)
print("2-cycle:", [mp.nstr(x, 15) for x in u], [mp.nstr(x, 15) for x in T(u)],
      " residual:", mp.nstr(mp.norm(T(T(u)) - u), 3))
mu = mp.eig(DT(T(u)) * DT(u))[0]
print("cycle multipliers:", [mp.nstr(abs(x), 10) for x in mu], "(both < 1: attracting)")
