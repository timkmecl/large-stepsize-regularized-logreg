"""Arithmetic check of Proposition 13 (explicit constants of Theorem 4 for rank <= 3, every
initialization) over a grid of (gamma, n): phase and block length bounds, the shrinkage
conditions inside Lemma 11, the conditions rho, eps = rho*ell_* <= gamma^2/(272n) and
c <= gamma^4/4096 of Lemma 12 and Theorem 4, the total time constant, and the largeness
conditions on B = eta/n for all B >= 16384 n/gamma^4 (checked on a logarithmic range).

Usage: python check_constants.py
"""
import math

bad = 0
for g in [10 ** (-k / 4) for k in range(0, 13)]:          # gamma from 1 down to 1e-3
    for n in [1, 2, 3, 5, 10, 100, 10 ** 4]:
        mu, c1 = g / 2, g ** 2 / 32
        c2, th = c1 / 2, mu ** 2 / 2
        A, Q = 16 / mu, 17 * n / g
        ell = math.log(2010 / g ** 4)
        L1 = 1 + math.log(n)
        c3 = g ** 8 / (1e8 * n * L1 * ell)
        C3 = 1.1e8 * n * L1 * ell / g ** 8
        C0 = 16 / (3 * math.e * th)
        Cph = 2 + 8 * math.log(2 * C0 / c2) / (3 * th * c2)
        ok = Cph <= 1367 * ell / g ** 4
        ok &= abs(4 * A / (mu * c1) - 8192 / g ** 4) < 1e-6 * 8192 / g ** 4
        ok &= 1 / math.log(1 + mu ** 2 / 16) <= 128 / g ** 2
        ok &= Q / A < n                                        # Q/A = 17n/32
        blk = 8193 / g ** 4 + 129 * L1 / g ** 2 * 1367 * ell / g ** 4   # per factor L = 1 + ln B
        Cb = 1.8e5 * L1 * ell / g ** 6
        ok &= blk <= Cb
        # shrinkage conditions inside Lemma 11 (Steps 2, 3, 7)
        ok &= c3 <= g ** 4 / (4096 * (1 + math.log(64 * n / g ** 2)))
        ok &= c3 <= g ** 6 / (3.6e5 * ell)
        ok &= g ** 6 / (3.6e5 * ell) * (1 + 1367 * ell / g ** 4) <= g ** 2 / 256
        # conditions of Lemma 12 / Theorem 4: c <= gamma^4/4096, rho <= c, eps <= 2 c Cb
        ok &= c3 <= g ** 4 / 4096 and c3 <= g ** 4 / 256
        ok &= c3 <= g ** 2 / (272 * n) and 2 * c3 * Cb <= g ** 2 / (272 * n)
        ok &= c3 + 2 * c3 * Cb < 1 / 4
        # total: 1 + (561 n Lambda / g^2)(ell_* + 1) <= C3 Lambda L
        ok &= 1 + 561 * n / g ** 2 * (Cb + 1) <= C3
        # largeness of B for all B >= Bmin = 16384 n / g^4
        Bmin = 16384 * n / g ** 4
        D = 1 + 4352 * n / g ** 4
        for e in range(0, 60, 3):
            B = Bmin * 10 ** e
            lnB = math.log(B); eta = n * B
            ok &= D <= B / 3 and 2 * D * B ** -5 <= g / 4 * math.log(B) and D * B ** -5 < 4 * lnB
            ok &= 2 * math.log(16 * eta / g ** 2) <= eta and B ** -6 <= g ** 2 / 32 and B >= n
            ok &= 2 * B ** -6 <= c1 * lnB / (Q * B)          # Step 6 of Lemma 11, block level
            ok &= 3 * B ** -6 <= c2 * lnB / (2 * Q * B)      # Step 6, phase level
            ok &= n * B ** -11 < c2 and B ** -6 <= c2 / 2 and 2 * B ** -6 <= mu * c2 / 2
            ok &= 544 / g ** 4 <= (g ** 4 / (512 * n)) ** -2  # 544/g^4 <= 1/lambda_0
        bad += not ok
        if not ok:
            print("FAIL", g, n)
print("grid points failing:", bad)
