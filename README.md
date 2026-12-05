# Large-stepsize gradient descent for regularized logistic regression

Code and formal proofs for

> Tim Kmecl, *Convergence of large-stepsize gradient descent for regularized logistic regression in two and three dimensions*, preprint, 2026.

The paper is in [`paper.pdf`](paper.pdf). It studies gradient descent on ℓ2-regularized logistic regression with separable data and stepsizes η up to a constant multiple of 1/(λ ln(1/λ)). In two dimensions, and more generally for data of rank at most three, gradient descent converges from every initialization, with an iteration count polylogarithmic in the condition number. This answers the question of Wu, Marion & Bartlett (NeurIPS 2025, [arXiv:2506.02336](https://arxiv.org/abs/2506.02336)) for these dimensions.

## Contents

- [`code/`](code/) holds Python scripts that stress-test the inequalities used in the proofs and reproduce the numerical experiments of Section 8. See [`code/README.md`](code/README.md) for setup and the list of scripts.
- [`lean/`](lean/) is a Lean 4 project with machine-checked proofs of all results of the paper, with no unproved steps. [`lean/LogReg/Statements.lean`](lean/LogReg/Statements.lean) states every definition and result of the paper in one file, and [`lean/README.md`](lean/README.md) maps the paper's proofs to the Lean files.
- [`paper.pdf`](paper.pdf) is the preprint.

## Quick start

Numerical checks (Python 3.10 or newer):

```bash
cd code
pip install -r requirements.txt
python check_lemma_c.py
```

Formal proofs (needs [elan](https://github.com/leanprover/elan)):

```bash
cd lean
lake exe cache get   # downloads the compiled Mathlib
lake build
```

The project pins Lean `v4.37.0-rc2` and Mathlib commit `f7f07b9fa9e0ae880ab5ee25997ece2152c55406` (see `lean/lean-toolchain` and `lean/lake-manifest.json`). Don't run `lake update`, which would move to a newer Mathlib.

## License

MIT. See [`LICENSE`](LICENSE).
