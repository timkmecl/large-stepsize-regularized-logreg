"""Shared utilities: l2-regularized logistic regression, gradient descent, and
hard-margin SVM (max-margin direction, margin, support vectors).

Conventions follow the paper: data are given as z_i = y_i x_i with ||z_i|| <= 1,
F(w) = (1/n) sum_i log(1 + exp(-z_i . w)) + (lam/2) ||w||^2,
and one GD step is w+ = (1 - eta*lam) w + (eta/n) sum_i s_i z_i with
s_i = sigmoid(-z_i . w).
"""
import numpy as np
from scipy.optimize import minimize
from scipy.special import expit


def weights(Z, W):
    """s_i(w) = sigmoid(-z_i . w); W may be a single vector or a batch (m, d)."""
    return expit(-(W @ Z.T))


def objective(Z, lam):
    """Return (F, grad F, Hessian F) for data Z (rows z_i) and regularization lam."""
    n = Z.shape[0]

    def F(w):
        return np.mean(np.logaddexp(0.0, -(Z @ w))) + 0.5 * lam * w @ w

    def grad(w):
        return -(Z.T @ weights(Z, w)) / n + lam * w

    def hess(w):
        s = weights(Z, w)
        return (Z.T * (s * (1 - s))) @ Z / n + lam * np.eye(Z.shape[1])

    return F, grad, hess


def minimizer(Z, lam, iters=500):
    """w_lambda by damped Newton's method (backtracking line search) from 0.

    F is strongly convex, so this converges globally; plain Newton steps can
    diverge on small-margin data, hence the line search. Iterates until the
    Newton step is at machine precision, since the distance to w_lambda is only
    controlled by |grad F| / lambda.
    """
    F, grad, hess = objective(Z, lam)
    w = np.zeros(Z.shape[1])
    for _ in range(iters):
        g = grad(w)
        step = np.linalg.solve(hess(w), g)
        if np.linalg.norm(step) <= 1e-14 * max(1.0, np.linalg.norm(w)):
            break
        t, f0, slope = 1.0, F(w), g @ step
        # accept the full step unless F increases beyond rounding; else backtrack
        if F(w - step) > f0 + 1e-13 * max(1.0, abs(f0)):
            while F(w - t * step) > f0 - 0.25 * t * slope and t > 1e-12:
                t *= 0.5
        w = w - t * step
    assert np.linalg.norm(np.linalg.solve(hess(w), grad(w))) <= 1e-10 * max(1.0, np.linalg.norm(w)), \
        "Newton did not converge"
    return w


def local_threshold(Z, lam, w_lam=None):
    """Exact local stability threshold 2 / lambda_max(Hessian F(w_lambda))."""
    if w_lam is None:
        w_lam = minimizer(Z, lam)
    _, _, hess = objective(Z, lam)
    return 2.0 / np.linalg.eigvalsh(hess(w_lam)).max()


def gd_step(Z, lam, eta, W):
    """One GD step, vectorized over a batch of iterates W (m, d) or a single w."""
    S = weights(Z, W)
    v = eta * (S @ Z) / Z.shape[0]
    return (1 - eta * lam) * W + v


def svm(Z):
    """Hard-margin SVM through the origin.

    Returns (unit max-margin direction u, margin gamma, support set S+, A3) where
    A3 says whether the support vectors with positive dual weight span the data
    (Assumption 3 of Wu-Marion-Bartlett).
    """
    n = Z.shape[0]
    K = Z @ Z.T
    res = minimize(lambda b: 0.5 * b @ K @ b - b.sum(), np.full(n, 0.1),
                   jac=lambda b: K @ b - 1, bounds=[(0, None)] * n,
                   method="L-BFGS-B", options={"ftol": 1e-15, "gtol": 1e-12})
    beta = res.x
    w = Z.T @ beta
    gamma = 1 / np.linalg.norm(w)
    S = np.where(beta > 1e-7 * beta.max())[0]
    a3 = np.linalg.matrix_rank(Z[S], tol=1e-9) == np.linalg.matrix_rank(Z, tol=1e-9)
    return w / np.linalg.norm(w), gamma, S, a3


def rotate_to_margin(Z):
    """Rotate 2-D data so that the max-margin direction is e1. Returns (Z_rot, gamma)."""
    u, gamma, _, _ = svm(Z)
    R = np.array([[u[0], u[1]], [-u[1], u[0]]])
    return Z @ R.T, gamma


def random_separable(rng, n, d, max_angle=1.3):
    """Random data with all z_i in an open half-space and ||z_i|| <= 1."""
    if d == 2:
        ang = rng.uniform(-max_angle, max_angle, n)
        r = rng.uniform(0.1, 1.0, n)
        return np.c_[r * np.cos(ang), r * np.sin(ang)]
    Z = rng.standard_normal((n, d))
    Z[:, 0] = np.abs(Z[:, 0]) + 0.3
    return Z / (np.linalg.norm(Z, axis=1, keepdims=True) * rng.uniform(1, 3, (n, 1)))
