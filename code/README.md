# Large-stepsize gradient descent for regularized logistic regression: numerical checks

Code for the numerical experiments in

> Tim Kmecl, *Convergence of large-stepsize gradient descent for regularized logistic regression in two and three dimensions*, preprint, 2026.

The paper proves that in two dimensions, gradient descent on ℓ2-regularized logistic regression with separable data converges from every initialization for every stepsize η ≤ c₀/(λ ln(1/λ)). This answers, for d = 2, the open question of Wu, Marion & Bartlett (NeurIPS 2025, [arXiv:2506.02336](https://arxiv.org/abs/2506.02336)). Section 7 extends this to data of rank at most three (in particular d = 3), from every initialization and for every stepsize up to a constant multiple of η_crit = 1/(λ ln(1/λ)), with constants independent of the initialization, by adapting the transition-time analysis of Wen, Wen & Teng ([arXiv:2610.01459](https://arxiv.org/abs/2610.01459)). The scripts below stress-test the inequalities used in the proofs and reproduce the experiments in Section 8.

## Setup

```bash
pip install -r requirements.txt   # numpy, scipy, mpmath; Python >= 3.10
```

Every script runs on a laptop CPU. Each accepts an optional argument that sets its size: the defaults are quick, and the comment at the top of each script gives the setting used in the paper.

## Scripts

| Script | What it checks | Paper | Default runtime |
| --- | --- | --- | --- |
| `check_lemma_c.py [trials]` | Lemma 6: invariance P(w⁺) ≤ θ₀ and descent, with θ₀ = (γ²/16)·min{1, η/n} and the largest shrinkage allowed, in d = 2–5 | Sec. 4, Sec. 8 | ~1 min |
| `check_stays.py [datasets] [budget]` | Lemma 9, Step 5: stay lengths compared with the bound K, at c = c₀ = γ⁴/256 | Sec. 5, Sec. 8 | ~4 min |
| `check_lemma_d.py [trajectories]` | Steps 6–7 of Lemma 9: growth a⁺ ≥ (1−ρ)(1+γ²)a and cap a⁺ ≤ 2η/γ at every wedge jump | Sec. 5, Sec. 8 | ~1 min |
| `global_search.py [seconds] [seed]` | Searches for non-convergent GD trajectories at small λ, with stepsizes up to 0.99 × the local stability threshold | Sec. 8 | 60 s |
| `rate_table.py [k]` | Iteration counts from w₀ = 0 for λ = 10⁻³ … 10⁻ᵏ (Table 2) | Sec. 8, Table 2 | ~4 min for k = 6 |
| `check_pwlam.py` | P(w_λ)/θ₀ at η = η_crit/4, and whether GD stays in the stable set | Sec. 8 | ~10 s |
| `check_norm.py [trials]` | Lemma 8(a)–(c) (potential outside the stable set) from w₀ = 0 in d = 3: ‖w_t − (2η/γ)e₁‖² ≤ 201η²/γ² and ‖w_t‖ ≤ 17η/γ before entry | Sec. 4, Sec. 8 | ~20 s |
| `check_d3_blocks.py [datasets]` | Section 7 on random rank-3 data from w₀ = 0: entry time vs. unregularized, ρτ, ‖w‖ ≤ 17η/γ, block-start properties of Lemma 12, large steps and returns | Sec. 7, Sec. 8 | ~30 s |
| `check_d3_hard.py [log10_eta_max]` | Worst-case rank-3 instances of Wen–Wen–Teng (150-digit arithmetic), tuned to unregularized and to regularized GD | Sec. 8 | ~40 min for 20 |
| `check_constants.py` | Arithmetic of Proposition 13 (explicit c♯₃, C♯₃, η♯₃ for rank ≤ 3, every initialization) over a grid of (γ, n) and B | Sec. 7 | <1 s |
| `check_uniform.py [seed] [datasets] [bounded]` | Theorem 4 and Lemma 8 from adversarial initializations (‖w₀‖ up to 10⁴η/γ) on rank-3 data: entry, norm-reduction potential, mass, separator; then entry from ‖w₀‖ = R₀ ∈ {1, 3, 6} compared with w₀ = 0 | Sec. 7, Sec. 8 | ~10 min |
| `fig_wedges.py [out.pdf]` | Figure 1: wedge switching and entry into the stable set in 2-D (200-digit arithmetic) | Sec. 5, Fig. 1 | ~1 min |
| `cycle_certify.py` | 60-digit computation of the attracting 2-cycle at moderate λ (ηλ ≈ 1.13) | Sec. 8 | ~5 s |

`common.py` holds the shared code: the objective, gradient and Hessian, vectorized GD, Newton's method for w_λ, and a hard-margin SVM for the margin, max-margin direction and support-vector condition.

## Expected output

Default settings, seeds fixed in the scripts:

```
$ python check_lemma_c.py 20000
tested 20000 points with P <= theta0
invariance violations: 0, descent violations: 0, max P(w+)/theta0 = 0.9995

$ python check_stays.py 200 50000
117 runs, 96 entered P <= theta0 within 50000 steps
19 completed stays after the first; max length / K = 0.0569

$ python check_lemma_d.py 60
60 trajectories, about 828 wedge jumps (the exact count can differ slightly across numpy/scipy versions)
growth violations: 0, cap violations: 0

$ python global_search.py 60
tested ~560 datasets (64 inits each), failures: 0     # count depends on machine speed

$ python rate_table.py 5
  lambda |  crit/4  /ln^2 |  1/sqrt  *sqrt |    eta=1
   1e-03 |      45    0.9 |      48    1.5 |     1090
   1e-04 |     108    1.3 |     195    1.9 |     5733
   1e-05 |     208    1.6 |     827    2.6 |    30750

$ python check_norm.py 2000
trajectories 2000   max Z/(201 eta^2/gamma^2) = 0.0199   max |w|/(17 eta/gamma) = 0.0087

$ python check_d3_blocks.py 300
c = 100 c0: 100/100 runs entered P <= theta0 within 4e5 steps
  max |w|/(17eta/gamma) 0.017   max rho*tau 7.0e-03
  max large steps 2   total returns 0   block checks all ok: True
  ...

$ python check_d3_hard.py 20
 log10(eta/3) | gamma_lb | unreg tau8 sigma |  c/c0 : tau8 tau8r  rho*tau8
      9        | 0.01581 |     9     7      | 1e+00:    9    9   4.6e-11 | ...
     20        | 0.01581 |    37    36      | 1e+00:   12   37   1.2e-10 | ...

$ python check_uniform.py 0 0 200
bounded starts: 1803 runs (R0 in 1,3,6; c in c0..100c0): entered 1803, max tau/tau(w0=0) 3.00

$ python cycle_certify.py
...
cycle multipliers: ['0.07901093485', '0.1784509042'] (both < 1: attracting)
```

The paper's runs used `check_lemma_c.py 150000`, `check_norm.py 2000`, `check_d3_blocks.py 300`, `check_d3_hard.py 20`, `check_stays.py 200 50000`, `check_lemma_d.py 400`, four `global_search.py 270 <seed>` runs with seeds 11–14, `rate_table.py 8` and `check_uniform.py 0 6 200`. Runs in `check_stays.py` that have not entered the stable set are still in the first phase of Lemma 9, whose length is about 1/ρ (over 2·10⁷ steps for those runs). That phase is accounted for in Theorem 3.

## Notes

- Data are given directly as z_i = y_i x_i with ‖z_i‖ ≤ 1, as in the paper.
- `cycle_certify.py` is a high-precision numerical computation, not an interval-arithmetic proof. The cycle is far outside the regime of the main theorem (λ = 0.0028, ηλ ≈ 1.13) and is not a counterexample to it.
- Numerical experiments support the proofs but do not replace them.

## License

MIT. See `../LICENSE`.
