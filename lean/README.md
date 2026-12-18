# Lean formalization

Machine-checked proofs, in Lean 4 with Mathlib, of all the results of

> T. Kmecl, *Convergence of large-stepsize gradient descent for regularized logistic
> regression in two and three dimensions*, 2026.

Everything compiles with no `sorry`. `#print axioms` on every main theorem shows only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

[`LogReg/Statements.lean`](LogReg/Statements.lean) collects, in one file, the definitions
(objective, GD step, Assumption 1, the constants) and the full statements of Lemma 1,
Lemmas 6, 8, 9, 11 and 12, Theorems 2–4, Corollary 5, Proposition 13 and Remark 16, each with the
paper's wording in a comment. Every definition there is restated with `rfl` and every
result is proved by citing the theorem that proves it, so the file is checked by
`lake build` and cannot drift from the proofs. To check the formalization against the
paper, it is enough to read that file.

## Building

```bash
# install elan (the Lean toolchain manager) once:
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
lake exe cache get     # downloads prebuilt Mathlib (~5 GB unpacked)
lake build             # about 2 minutes on a laptop
```

Toolchain: `leanprover/lean4:v4.37.0-rc2`. Mathlib is pinned in `lake-manifest.json`
(commit `f7f07b9f`).

## Files (about 10,600 lines)

| File | Contents | Paper |
| --- | --- | --- |
| `LogReg/Scalar.lean` | `s(m) = 1/(1+eᵐ)`, `ℓ(m) = log(1+e⁻ᵐ)`, their derivatives, (F2)–(F4), second-order Taylor bounds | Lemma 1 |
| `LogReg/Setup.lean` | data (`Separable`), `F`, `gradF`, `gdStep`, `G`, `P`, `v`, `θ₀`, (F1) | Sec. 2, Lemma 1 |
| `LogReg/StableSet.lean` | Lemma 6 (i) invariance and (ii) descent | Lemma 6 |
| `LogReg/Lemma6.lean` | `gradF` is the gradient of `F`; PL inequality; the linear rate; convergence to the unique minimizer; Lemma 6 in the paper's form | Lemma 6 |
| `LogReg/Lemma8.lean` | entropy inequality (7), inequality (8), (9), parts (a)–(d), and versions with `θ = θ₀` | Lemma 8 |
| `LogReg/Wedge.lean` | Lemma 9, Steps 0, 2, 3, 4 and 6 (wedges, active samples, margin growth, jumps), and the potential that replaces the integral of Step 5 | Lemma 9 |
| `LogReg/Lemma9.lean` | Lemma 9, Steps 1, 5 and 7 (the counting argument), and Lemma 9 for `d = 2` as stated in the paper | Lemma 9 |
| `LogReg/Theorem2.lean` | the case `η < 1` (`F` is `(1/4 + λ)`-smooth), the parameter checks of "Standing consequences of (3)" (`standing`) and of the proof of Theorem 2, and Theorem 2 | Thm. 2, Sec. 3, Sec. 6 |
| `LogReg/EntryTime.lean` | the counting of Lemma 9 on a finite window: an explicit bound `T₁ + L₁ + J·M` on the entry time | proof of Thm. 3, Phase A |
| `LogReg/Numerics.lean` | elementary inequalities: `λ ln(1/λ) ≤ 2√λ`, `λ ln²(1/λ) ≤ γ⁴/1024`, `x/2 ≤ ln(1+x)`, `(1-ρ)^k ≤ e^{-ρk}` | proof of Thm. 3 |
| `LogReg/Theorem3.lean` | Phase B (`phaseB`) and Theorem 3 | Thm. 3, Sec. 6 |
| `LogReg/AuxProcess.lean` | Section 7: `ω`, the facts (A.1), the process `AuxProcess` ((A1)–(A3)), the unrolled recursion (A.2), Step 2 of the proof of Lemma 11 | Lemma 11 |
| `LogReg/AuxRankOne.lean` | Lemma 11, Step 3: the rank-one case, and Lemma 11 for `r = 1` | Lemma 11 |
| `LogReg/AuxGeom.lean` | `P = I - uuᵀ` (`projU`), its norm and inner-product identities, the rank drop, and Step 1 (`restrict`: restriction to the span of the data) | Lemma 11 |
| `LogReg/AuxPhase.lean` | Steps 4–6 and 8: one phase (`R > μb_s/4`, `S` nonempty and proper, `0 < p_t ≤ R`, `ν_t ≤ -κc/4`, `b_σ ≥ (1+μ²/16) b_s`) | Lemma 11 |
| `LogReg/AuxSub.lean` | Step 7: the projected process `sub` and its rank, and the phase lemma with the bootstrap | Lemma 11 |
| `LogReg/AuxLemma11.lean` | Step 9: counting phases (`count_phases`), the constants, the induction, and Lemma 11 | Lemma 11 |
| `LogReg/Traj.lean` | GD trajectories in weight form (`Traj`): `w_t = E_t + Σ A_i(t) z_i`, (Agrowth), margin and norm telescoping, Step 1 of Lemma 12 | Sec. 7.3 |
| `LogReg/Blocks.lean` | Lemma 12, Steps 2–3: the block geometry, the block as an auxiliary process (`block`), its rank, and the end of a block (`block_end`) | Lemma 12 |
| `LogReg/Lemma12.lean` | Lemma 12, Steps 4–6 (`a_return`, `a_large`, `unit`, `count_units`) and Lemma 12 | Lemma 12 |
| `LogReg/Thm4Setup.lean` | (K1), (K2), (K4) in any space (`standing_gen`), the reduction to the span (`traj_starProj`, `P_starProj`), the projected separator (`sep_proj`) | Sec. 7.4 |
| `LogReg/Thm4Core.lean` | Proof of Theorem 4: the transient (P1)–(P3) (`transient`), rank one (`entry_rank_one`), rank `≥ 2` via Lemma 12 (`entry_rank_two`) | Thm. 4 |
| `LogReg/Theorem4.lean` | The constants `η♯_r, c♯_r, C♯_r` and Theorem 4 | Thm. 4 |
| `LogReg/Corollary5.lean` | Uniform constants for `r ≤ 3` (`cor5_large`) and the convergence part of Corollary 5 | Cor. 5 |
| `LogReg/Cor5Rate.lean` | The rate `T(ε)` of Corollary 5, the full statement (`cor5_of_large` for given constants), and the case `d = 3` | Cor. 5 |
| `LogReg/HighRank.lean` | The same rate for data of any rank `r ≥ 3`, at `η = c♯_r/(λΛ^{r-2})` | Rem. 16 |
| `LogReg/Statements.lean` | The definitions and the statements of all results of the paper, in one place | all |
| `LogReg/Hessian.lean` | (F4): `∇²F ⪯ (λ+G)I` along lines (`hessian_le`), with the first and second derivatives of `s ↦ F(w + sh)` | Lemma 1 |
| `LogReg/Prop13Num.lean` | The constants `ℓ_γ`, `C_b`, `c♯₃`, `C♯₃`, `η♯₃` and the scalar inequalities of App. A.3 (phase length, number of phases, block length, `ε_*`, `λ₁`) | Prop. 13 |
| `LogReg/Prop13Aux.lean` | Lemma 11 for the blocks (`aux_expl`) and Lemma 12 for `r ≤ 3` (`lemma12_expl`) with explicit constants | Prop. 13 |
| `LogReg/Prop13.lean` | Theorem 4 and Corollary 5 with the constants of Proposition 13, and Proposition 13 | Prop. 13 |

## Paper → Lean

| Paper | Lean theorem |
| --- | --- |
| Lemma 1 (F4), `∇²F ⪯ (λ+G)I` | `LogReg.hessian_le` (second derivative along every line) |
| **Theorem 2** | `LogReg.theorem2` |
| **Theorem 3** | `LogReg.theorem3` |
| Theorem 3, Phase A (entry time) | `LogReg.WedgeHyp.entry_time` |
| Theorem 3, Phase B | `LogReg.phaseB` |
| Classical case `η < 1` | `LogReg.smooth_descent` with `LogReg.converges_of_descent` |
| Condition of Lemma 8 (d) for `1 ≤ η < n` (proof of Thm. 2) | `LogReg.lemma8d_condition` |
| Lemma 6 (i), (ii) | `LogReg.lemma6` |
| Lemma 6, "Consequences" | `LogReg.lemma6_trajectory` |
| `∇F` is the gradient of `F` | `LogReg.hasFDerivAt_F`, `LogReg.hasGradientAt_F`, `LogReg.gdStep_eq_gradient` |
| `w_λ` is unique | `LogReg.minimizer_unique` |
| Eq. (7) (entropy inequality) | `LogReg.inner_v_le` |
| Lemma 8, eq. (8) | `LogReg.lemma8_ineq` (general `θ`: `LogReg.Z_step`) |
| Lemma 8, eq. (9) and (a)–(c) | `LogReg.lemma8_large` |
| Lemma 8 (d) | `LogReg.lemma8_moderate` |
| Lemma 9 (for `ℝ²`, hypotheses as in the paper) | `LogReg.lemma9` |
| Lemma 9 (data in a plane, any dimension) | `LogReg.WedgeHyp.entry` |
| (A.1) | `LogReg.omg_add_le`, `LogReg.omg_mul_le` |
| (A.2) and `(1-ρ)^k ∈ [1/2, 1]` | `LogReg.AuxProcess.unroll`, `LogReg.AuxProcess.pow_mem` |
| Lemma 11, Step 2 | `coord_step`, `coord_lower`, `T_le`, `err_sum`, `disc_err_le`, `coord_mono`, `coord_stays` (namespace `LogReg.AuxProcess`) |
| Lemma 11, Step 3 | `LogReg.AuxProcess.c_decay`, `LogReg.AuxProcess.rank_one_core` |
| Lemma 11 for rank one | `LogReg.AuxProcess.rank_one`, `LogReg.AuxProcess.lemma11_rank_one` |
| Lemma 11, Step 1 | `LogReg.AuxProcess.restrict` |
| Lemma 11, Step 4 | `LogReg.AuxProcess.R_gt` |
| Lemma 11, Step 5 | `S_nonempty`, `S_ne_univ`, `S_card_lt` |
| Lemma 11, Step 6 | `pc_bounds`, `sum_Sc_le`, `sum_S_ge`, `nu_le` |
| Lemma 11, Step 7 | `LogReg.AuxProcess.sub`, `subM`, `sub_r` |
| Lemma 11, Step 8 | `LogReg.AuxProcess.b_growth` |
| Lemma 11, Steps 4–8 (one phase) | `LogReg.AuxProcess.phase` |
| Lemma 11, Step 9 | `LogReg.count_phases`, `LogReg.AuxProcess.T_le_core`, `LogReg.lemma11_le` |
| **Lemma 11** | `LogReg.lemma11` |
| (Agrowth), `w_t = E_t + Σ A_i z_i` | `LogReg.Traj.a_step`, `a_iter`, `w_decomp` |
| Lemma 12, Step 1 (A.10) | `LogReg.Traj.norm_w_le`, `sumA_ge` |
| Lemma 12, Step 2 | `al_pos`, `al_Gc`, `m_Gc_ge`, `G_ne_univ` (namespace `LogReg.Traj`) |
| Lemma 12, Step 3 | `LogReg.Traj.block`, `block_r`, `block_end` |
| Lemma 12, Step 4 | `LogReg.Traj.a_return` |
| Lemma 12, Step 5 | `LogReg.Traj.a_large` |
| Lemma 12, Step 6 | `LogReg.Traj.unit`, `LogReg.count_units`, `LogReg.Traj.blocks_core` |
| **Lemma 12** | `LogReg.lemma12` |
| **Theorem 4** | `LogReg.theorem4` |
| **Corollary 5** | `LogReg.corollary5_full` (all claims), `LogReg.corollary5` (convergence), `LogReg.corollary5_dim3` (`d = 3`) |
| **Remark 16** (rate for rank `r ≥ 3`) | `LogReg.remark_highrank` (`rate_of_large_k`, `time_le_k`, `decay_after_entry`) |
| Prop. 13: phase length `≤ 1367 ℓ_γ/γ⁴` | `LogReg.Crank1_le`, `LogReg.AuxProcess.rank_one_expl` |
| Prop. 13: number of phases, block length `C_b ≤ 1.8·10⁵ (1+ln n) ℓ_γ/γ⁶` | `LogReg.n0_le_expl`, `LogReg.rank2_total`, `LogReg.AuxProcess.aux_expl` |
| Prop. 13: largeness of `B` (`D ≤ B/3`, …) | `LogReg.AuxProcess.big_expl`, `LogReg.B_facts3` |
| Prop. 13: shrinkage conditions (table rows 1–2) | `LogReg.eps3_le_epsRank1`, `LogReg.phase_window` |
| Prop. 13: conditions of Theorem 4, total | `LogReg.cs3_le_eps`, `LogReg.cs3_le_block`, `LogReg.Cs_le_Cs3` |
| Lemma 12 for `r ≤ 3`, explicit | `LogReg.Traj.lemma12_expl` |
| Theorem 4 for `r ≤ 3`, explicit | `LogReg.theorem4_expl` |
| Corollary 5, explicit | `LogReg.corollary5_expl`, `LogReg.corollary5_dim3_expl` |
| `λ₁ ≥ γ¹²/(8·10¹⁰ n⁵)` (Sec. 7.1) | `LogReg.lam1_ge` |
| **Proposition 13** | `LogReg.proposition13` |

## How the statements are set up

- **Space.** The results hold in any real inner product space `E`, so they are dimension-free
  as in the paper. The trajectory statement (convergence to `w_λ`) assumes `E` is complete.
- **Data.** Data are given as `z i = y_i x_i` with `‖z i‖ ≤ 1` and a unit vector `e₁` with
  `⟪z i, e₁⟫ ≥ γ > 0`. `γ ≤ 1` is derived from the other assumptions.
- **Gradient.** `gradF` is written out explicitly, and `hasGradientAt_F` proves that it is
  Mathlib's `gradient` of `F`. So `gdStep` is exactly `w - η ∇F(w)`.
- **Entry time.** Where the paper says "for every `t < τ`", the Lean statements assume
  `θ₀ < P(w_t)` at the times concerned. Part (b) states `T = min{t₀, τ}` as the first time
  with `Z_T ≤ Z_*` or `P(w_T) ≤ θ₀`.
- **The optimal value.** `F*` is `⨅ y, F y`. That the infimum is attained, by a unique
  minimizer, is proved rather than assumed.

- **Proposition 13.** `proposition13 n γ` (for `n ≥ 1`, `γ ∈ (0, 1]`) states `η♯₃ ≥ n`,
  `0 < c♯₃ ≤ c₀`, `C♯₃ ≥ 0` and `λ₁ ≥ γ¹²/(8·10¹⁰ n⁵)`; Theorem 4 for every `r ≤ 3` with
  `(η♯_r, c♯_r, C♯_r) = (16384 n²/γ⁴, γ⁸/(10⁸ n (1+ln n) ℓ_γ), 1.1·10⁸ n (1+ln n) ℓ_γ/γ⁸)`
  (`theorem4_expl`); and Corollary 5 with `η♯₃`, `c♯₃`, `λ₁ = γ⁴/(288 n (η♯₃)²)` and the
  rate constant `K = max{0, 1 + 2C♯₃ + (6 ln(513/γ⁴) + ln(290/γ²) + 10)/c♯₃}`
  (`corollary5_expl`). These reuse the general proofs: `entry_bound` (Theorem 4 for given
  constants and a Lemma 12 for the rank at hand), `finish_entry` (Lemma 6 after the entry)
  and `cor5_of_large` (Corollary 5 for given constants).
- **Lemma 1 (F4).** `hessian_le` states `∇²F ⪯ (λ + G) I` along lines: for
  `φ(s) = F(w + s h)`, `φ''(t) ≤ (λ + G(w + t h)) ‖h‖²`.
- **Theorem 3.** `theorem3` is stated for data in `ℝ²` with `0 < λ ≤ λ₀`,
  `ln(1/λ) ≥ γ² K_*/64`, `w 0 = 0` and `η = c₀/(λ ln(1/λ))`. The `O(·)` of the paper is made
  explicit: for `ε ∈ (0, 1]`, `F(w_t) − F* ≤ ε` for every `t ≥ 2000 γ⁻⁴ Λ (Λ + ln(1/ε))`,
  with `Λ = ln(1/λ)`. The constant splits as entry by time `1731 Λ²/γ⁴` (Phase A) plus
  `256 Λ (Λ + ln(1/ε))/γ⁴` steps of linear convergence (Phase B).
- **Theorem 2.** `theorem2` is stated for data `z : Fin n → EuclideanSpace ℝ (Fin 2)`,
  `0 < λ ≤ λ₀` and `0 < η ≤ c_λ / (λ ln(1/λ))`, with `c_λ = min{γ⁴/256, γ² ln(1/λ)/(4K_*)}`
  (`clam`), and any initialization `w 0`. It concludes that `w_t` converges to a minimizer
  of `F` (unique by `minimizer_unique`), and that `F(w_t)` is non-increasing from some `t₀` on.
- **Lemma 9.** `lemma9` is stated for `z : Fin n → EuclideanSpace ℝ (Fin 2)`, with
  `η ≥ n`, `0 < λ ≤ λ₀`, (K1), (K2) and (K3) exactly as in the paper, and an arbitrary
  initialization `w 0`. The second axis `e₂` is constructed (`perp e₁`). The abstract
  version `WedgeHyp.entry` holds in any inner product space when the data lie in a plane
  `z_k = p_k e₁ + q_k e₂` with `‖e₂‖ ≤ 1`. It does not need `e₂ ⊥ e₁`.

## Differences from the paper's proofs

- **Lemma 6 (ii)** is proved sample by sample, with the one-variable Taylor bound
  `ℓ(m+δ) ≤ ℓ(m) − s(m)δ + Mδ²/2`, instead of a Hessian bound at one point of the segment.
  Along the segment, each sample's curvature is at most `e^P s_k^{1−ρ}`. After Jensen this
  gives the same bound, `η G(ξ) ≤ 2θ₀`, as in the paper, and it avoids multivariate Hessians.
- **Lemma 8.** The general inequality (8) holds for any `θ > 0`, not only `θ₀`.

- **Lemma 9, Step 5.** The bound `1 + ∫₀^m̄ dm/δ(m)` on the number of steps is replaced by
  a potential `psi` (`Wedge.lean`) that grows by at least one per step. It is linear for
  `m ≤ 0`, equal to `eᵐ/D` up to `m* = m̄ − ln(2n)`, and linear afterwards. Its range gives
  the same constant as the paper, so stays after the first last at most
  `4n/γ² + 32(1 + ln 2n)/γ⁴ + 1 = K_* − 2` steps. The stays and jumps are not indexed
  explicitly: the proof shows that after every jump another jump follows within `K_* − 1`
  steps, and that `a` grows by the factor `1 + γ²/2` from one to the next.
- **Lemma 9, Step 0 (c).** Only `2η e^{−γA} ≤ γ²θ₀/4` is used. The second inequality,
  `e^{−γA} ≤ γ²/(8n)`, is not needed.

- **Theorem 2, case `η < 1`.** The paper cites classical theory. Here it is proved
  directly: `F` is `(1/4 + λ)`-smooth (per sample, `ℓ'' = s(1−s) ≤ 1/4`), so each step
  decreases `F` by `(η/2)‖∇F‖²`, and the convergence argument of Lemma 6 applies from `t₀ = 0`.
- **Standing consequences, (K2) for `η < n`.** The bound `λ ln(1/λ) ≤ 2√λ` is used in place
  of the paper's `λ ln(1/λ) ≤ √λ` (from `√λ ln(1/λ) ≤ 2/e`). The factor 2 is absorbed by
  `√λ ≤ γ⁴/(512n)`, so (K2) still holds.
- **Proof of Theorem 2, case `1 ≤ η < n`.** The check of `λ(R/γ + η)² ≤ θ₀/2` uses
  `γ² ln(16n/γ²) ≤ 8√n` in place of `γ²L ≤ ln(16n) + 1/e` and `(ln(16n) + 1)² ≤ 16n`. The
  conclusion is the same, with ratio `136/8192 < 1`.

- **Theorem 3, Phase A, `2 ln(η/θ₀) ≤ η`.** The paper uses `λ^{1/4} Λ ≤ 0.552`, from the
  monotonicity of `x^{1/4} ln(1/x)`. Here `ln(η/θ₀) ≤ 2Λ` (from (d) of Step 0) and
  `4λΛ² ≤ c₀`, which follows from `λ ln²(1/λ) ≤ γ⁴/1024`. That bound is proved with
  `y = λ^{-1/4} ≥ 22` and `ln y ≤ 0.17 y`.
- **Theorem 3, counting.** The paper's `T_A ≤ t_⋆ + S₁ + N K_*` becomes `T₁ + L₁ + J·M`, with
  `T₁ = ⌈1/ρ⌉`, `L₁ ≤ 32(1 + ln 2n)/γ⁴ + 68n/γ³ + 2` (the paper's `S₁`), `M ≤ K_* − 1`, and
  `J ≤ 4Λ/γ² + 1` jumps (from `ln(1 + γ²/2) ≥ γ²/4` and `2η/(γA) ≤ 1/λ`).
  `n ≤ 16Λ` and `32(1 + ln 2n)/γ⁴ ≤ 64Λ/γ²` come from `Λ ≥ γ²K_*/64`, as in the paper.
- **Theorem 3, Phase B.** As in the paper: `‖w_t‖ ≤ 1/λ` from `w₀ = 0`, the margins are
  positive at entry, so `F(w_τ) − F* ≤ 1 + 1/(2λ) ≤ 1/λ`, and the rate `1 − ρ` of Lemma 6.

- **Lemma 11, setting.** `AuxProcess` contains (A1)–(A3) and the standing assumptions on the
  constants and the data. (A4) refers to the constant `ε_*` of the lemma, so the lemmas
  assume its two parts separately: `ρT ≤ 1/2`, and `ρ(1 + ln B) ≤ ε_*` (or, inside the
  proofs, the bound on `ρ ln B` actually used).
- **Lemma 11, Step 2.** The growth bounds are proved for every direction `v` with `‖v‖ ≤ 1`
  and `⟪v, y_i⟫ ≥ μ`, not only for `v⋆`; Step 3 uses them with the direction of the line.
  `b_t ≥ μct/4` is proved by induction directly (from `ρt ≤ 1/2`), without the geometric sum.
- **Lemma 11, Step 3.** Step 1 (restriction to the span) is not needed here: rank one gives
  `y_i = β_i u` for a unit vector `u`, oriented so that `⟪v⋆, u⟫ ≥ 0`, and then `β_i ≥ μ`.
  The margins only see `⟪x_t, u⟫`. The constants are explicit: `B₀ = 1 + 2E/(μc)`,
  `ε_* = μ²c/(16(1 + ln⁺(m/c)))` and `C = 2 + 8 ln⁺(2C₀/c)/(3θc)`.

- **Lemma 11, statement.** `lemma11` quantifies over the inner product space inside the
  `∃ C B₀ ε_*`, so the constants are independent of the space, as the paper says.
  `lemma11_le` proves the lemma for all sample counts `m' ≤ m` at once, with
  `C ≥ 0`. The paper's `0 < μ ≤ 1` is not assumed: `μ ≤ 1` follows from the data.
- **Lemma 11, Step 1.** `restrict` replaces `x_t`, `e_t` by their orthogonal projections
  onto `V = span{y_i}` and `v⋆` by its normalized projection (Mathlib's `starProjection`).
  Only `u ∈ V` (for the rank drop) depends on it.
- **Lemma 11, Steps 5–7.** The stopping time `σ` is `Nat.find`.
- **Lemma 11, Step 7.** `q̂` is defined in closed form, `q̂_{s+k} = P x_{s+k} - (1-ρ)^k P x_s`,
  and its recursion is proved; `x_t = p_t u + q_t` is replaced by the identity
  `⟪x, y⟫ = ⟪Px, Py⟫ + ⟪x, u⟫⟪u, y⟫`. The samples in `S` are reindexed by `Fin |S|`
  through `Finset.equivFin`.
- **Lemma 11, Step 6.** The condition `(E+1)B⁻⁶ ≤ c ln B/(QB)` is used in the form
  `(E+1)Q ≤ cB⁵` (with `ln B ≥ 1`). All thresholds on `B` are collected in `Big` and follow
  from `B ≥ B₀` with an explicit `B₀` (`B0top`).
- **Lemma 11, Steps 8–9.** The counting is
  `count_phases` (reusable for Lemma 12), with `n₀ = ⌈ln⁺(QB/(A_μ ln B))/ln(1+μ²/16)⌉ + 1`
  phases. The constants at level `m` are `C₃ = 64/(μ²c) + 1 + K₁C₂`, `ε₃ = min(ε₂, δ_μ/(1+C₂))`,
  with `K₁ = (1 + ln⁺Q)/ln(1+μ²/16) + 2`, and the constants of the projected processes
  `(C₂, B₂, ε₂)` at `(μ, c/2, 2Q, E+1)`.

- **Lemma 12, the entry time.** The hypotheses (`Traj.L12`) use a horizon `T` with
  `P_t > θ₀ = γ²/16` for `t < T` and (P1) on `[t_a, T]`, in place of `τ`. The proof uses
  nothing else about `τ`, and every block is finite by construction. Taking `T = t_b` gives
  the paper's statement, with (P1) needed only up to `t_b`.
- **Lemma 12, constants.** `‖w_t‖ ≤ 9a_t/(8γ)` replaces `1.13 a_t/γ`, and `M ≥ (2/5) γ a_s`
  replaces `M ≥ 0.41 γ a_s`; both are slightly stronger and give the same factor
  `1 + γ²/3` for a returning block.
- **Lemma 12, Step 3.** `𝒢 ≠ ∅` is derived from the retained mass at `s`. The
  separator of the block, `P e₁/‖P e₁‖`, does not need to lie in the span of the data,
  because Lemma 11 restricts to the span itself.
- **Lemma 12, Step 6.** The units are formalized by `unit` (a unit from `s ∈ [t_a, t_b)`
  lasts at most `ℓ_* + 1` steps and reaches `t_b` or multiplies `a` by `1 + γ²/(140n)`)
  and counted by `count_units`, with `⌊ln(17η/(γA))/ln(1+γ²/(140n))⌋ + 1 ≤ N` units.
- **Lemma 12, statement.** The constants `C_b, B₀, ε_*` come from one call of `lemma11_le`
  at `m = n - 1`, which covers all `m ≤ n - 1`; they depend only on `n` and `γ`.

- **Theorem 4, `e₁ ∈ V`.** As in the paper, `e₁` is replaced by `P_V e₁/‖P_V e₁‖`
  (`sep_proj`).
- **Theorem 4, reduction to the span.** Instead of `w_t = w_t^V + (1-ρ)^t w₀^⊥`, the proof
  uses that `P_V w_t` is itself the GD trajectory from `P_V w₀` (`traj_starProj`), with the
  same `P` (`P_starProj`), and `t₁` is monotone in `‖w₀‖` (`entryT1_mono`).
- **Theorem 4, constants.** `η♯_r = n(|B₀| + n + 3 + 32/γ²) + 256/γ²`,
  `c♯_r = min{γ⁴/4096, ε_*/2^k, γ²/(272n2^{k₀}(C_b+1))}` (the paper's `c₀` entry is implied,
  since `γ⁴/4096 ≤ c₀`), `C♯_r = 562n(C_b+1)/γ²`. The condition `2 ln(η/θ₀) ≤ η` is derived
  from `η ≥ 256/γ²` via `ln y ≤ 2√y`. The rank-one case uses `ηe^{-128Λ} ≤ ηλ² ≤ λ < θ₀`,
  which is shorter than the paper's comparison with `ln(η/θ₀)`. The hypothesis `γ ≤ 1` is
  not assumed (it follows from the data), and `ℝ^d` is any complete real inner product space.
- **Theorem 4, entry time.** The `τ` returned is the first entry time (`P(w_t) > θ₀` for
  `t < τ`), so the monotonicity of `F` holds from the paper's `τ`. The statement also records
  `η♯_r ≥ 256/γ²`, used in Corollary 5.
- **Corollary 5.** `η♯_3 = max{η♯_1, η♯_2, η♯_3}` and `c♯_3 = min{c♯_1, c♯_2, c♯_3}`, as in the
  paper. The gap at
  entry is bounded by `290(1 + ‖w₀‖²)/(γ²λ)` (the paper has 580), using the first entry time
  `τ₀ ≤ τ`, for which Lemma 8 (b)–(c) give `‖w_{τ₀}‖ ≤ ‖w₀‖ + 17η/γ`. The rate is explicit:
  `K = max{0, 1 + 2C♯_3 + (6 ln(513/γ⁴) + ln(290/γ²) + 10)/c♯_3}`.
  `corollary5_dim3` states the result for `ℝ³` without a rank hypothesis.

- **Proposition 13, number of phases.** The Lean count of phases is
  `⌈X/ln(1+μ²/16)⌉ + 1`, one more than the paper's `1 + X/ln(1+μ²/16)`, so it gives
  `130 (1+ln n) L/γ²` in place of `129 (1+ln n) L/γ²`. The rank-two block bound becomes
  `L(8193/γ⁴ + 177710 (1+ln n) ℓ_γ/γ⁶)`, still at most `1.8·10⁵ (1+ln n) ℓ_γ L/γ⁶`
  because `ℓ_γ ≥ 4`. All other numbers of Appendix A.3 are as in the paper.

No step of the paper's proofs failed to formalize.
