/-
# The paper's results, as proved in Lean

This file collects the definitions and the statements of the results of

  T. Kmecl, *Convergence of large-stepsize gradient descent for regularized logistic
  regression in two and three dimensions*, 2026,

so that they can be checked against the paper in one place. Each definition is restated
with `rfl`, and each result is restated in full and proved by citing the theorem that
proves it elsewhere in the project. The file is compiled with the project, so these
statements cannot drift from what is proved.

To check what is proved, it is enough to read this file: the definitions in Part 1 and the
statements in Parts 2–4. Lemmas 11 and 12 (Part 3) also use the structures `AuxProcess`
(`AuxProcess.lean`, hypotheses (A1)–(A3)) and `Traj`, `Traj.L12` (`Traj.lean`, `Blocks.lean`,
the hypotheses of Lemma 12). The main results, Theorems 2–4, Corollary 5 and
Proposition 13, use only the definitions of Part 1.

Notation: the data are `z i = y_i x_i` (`z : Fin n → E`), the paper's `λ` is `lam`, and
`⟪x, y⟫` is the inner product. `E` is any real inner product space (complete where a
minimizer is needed); `E2` is `ℝ²`.
-/
import LogReg

open Real Set Finset Module Filter Topology
open scoped RealInnerProductSpace

namespace LogReg.Paper

open LogReg

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-! ## Part 1. Definitions -/

section Definitions

variable (z : Fin n → E) (γ η lam : ℝ) (w : E) (m : ℝ)

/-- The logistic weight `s(m) = 1/(1 + eᵐ)` and the loss `ℓ(m) = ln(1 + e⁻ᵐ)`. -/
example : sig m = (1 + exp m)⁻¹ := rfl
example : ell m = log (1 + exp (-m)) := rfl

/-- Assumption 1: `n ≥ 1`, `‖z_i‖ ≤ 1`, and a unit vector `e₁` with `⟪z_i, e₁⟫ ≥ γ > 0`.
`γ` need not be the largest such number. -/
example (e₁ : E) : Separable z γ e₁ ↔
    0 < n ∧ (∀ i, ‖z i‖ ≤ 1) ∧ 0 < γ ∧ ‖e₁‖ = 1 ∧ ∀ i, γ ≤ ⟪z i, e₁⟫ :=
  ⟨fun h => ⟨h.n_pos, h.norm_le, h.gamma_pos, h.e₁_norm, h.sep⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- The objective `F(w) = (1/n) Σ ℓ(⟪z_i, w⟫) + (λ/2)‖w‖²`, its gradient, and one GD step. -/
example : F z lam w = (1 / n : ℝ) * ∑ i, ell ⟪z i, w⟫ + lam / 2 * ‖w‖ ^ 2 := rfl
example : gradF z lam w = lam • w - (1 / n : ℝ) • ∑ i, sig ⟪z i, w⟫ • z i := rfl
example : gdStep z η lam w = w - η • gradF z lam w := rfl

/-- `gradF` is Mathlib's gradient of `F`, so `gdStep` is `w - η ∇F(w)`. -/
example [CompleteSpace E] : gdStep z η lam w = w - η • gradient (F z lam) w :=
  gdStep_eq_gradient η lam w

/-- `F* = inf F`. -/
example : Fstar z lam = ⨅ y : E, F z lam y := rfl

/-- `G(w) = (1/n) Σ s(⟪z_i, w⟫)`, `P = ηG`, `v = -η ∇L`, and `θ₀ = (γ²/16) min{1, η/n}`. -/
example : G z w = (1 / n : ℝ) * ∑ i, sig ⟪z i, w⟫ := rfl
example : P z η w = η * G z w := rfl
example : v z η w = (η / n : ℝ) • ∑ i, sig ⟪z i, w⟫ • z i := rfl
example : theta0 γ η n = γ ^ 2 / 16 * min 1 (η / n) := rfl

/-- The constants of Section 3: `c₀ = γ⁴/256`, `λ₀` (equation (3)), `K_*`, and `c_λ`. -/
example : c0 γ = γ ^ 4 / 256 := rfl
example : lam0 γ n = min (γ ^ 2 / (32 * n)) ((γ ^ 4 / (512 * n)) ^ 2) := rfl
example : Kstar γ n = 4 * n / γ ^ 2 + 32 * (1 + log (2 * n)) / γ ^ 4 + 3 := rfl
example : clam γ n lam = min (c0 γ) (γ ^ 2 * log (1 / lam) / (4 * Kstar γ n)) := rfl

/-- The entry time `t₁ = 1 + (6/ρ) ln(2 + 512ρW/γ⁴ + γW/(12η))` of Theorem 4, `W = ‖w₀‖`. -/
example (ρ W : ℝ) :
    entryT1 γ η ρ W = 1 + 6 / ρ * log (2 + 512 * ρ * W / γ ^ 4 + γ * W / (12 * η)) := rfl

/-- The rate constant of Corollary 5. -/
example (c3 C3 : ℝ) :
    Krate γ c3 C3 = 1 + 2 * C3 + (6 * log (513 / γ ^ 4) + log (290 / γ ^ 2) + 10) / c3 := rfl

/-- The constants of Proposition 13: `ℓ_γ`, `c♯₃`, `C♯₃`, `η♯₃`. -/
example : ellg γ = log (2010 / γ ^ 4) := rfl
example : cs3 n γ = γ ^ 8 / (100000000 * n * (1 + log n) * ellg γ) := rfl
example : Cs3 n γ = 110000000 * n * (1 + log n) * ellg γ / γ ^ 8 := rfl
example : ηs3 n γ = 16384 * n ^ 2 / γ ^ 4 := rfl

end Definitions

/-! ## Part 2. Lemma 1 and the two-dimensional results -/

section Lemma1

/-- **Lemma 1 (F1).** `‖v(w)‖ ≤ P(w)`, `⟪v(w), e₁⟫ ≥ γ P(w)`, and `‖v‖² ≥ γ² P²`. -/
theorem lemma1_F1 {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {η : ℝ}
    (hη : 0 ≤ η) (w : E) :
    ‖v z η w‖ ≤ P z η w ∧ γ * P z η w ≤ ⟪v z η w, e₁⟫ ∧ γ ^ 2 * P z η w ^ 2 ≤ ‖v z η w‖ ^ 2 :=
  ⟨norm_v_le hd.norm_le hη w, inner_v_e₁ hd.sep hη w,
    sq_le_norm_v_sq hd.gamma_pos.le hd.e₁_norm hd.sep hη hd.n_pos w⟩

/-- **Lemma 1 (F2).** `s(m - δ) ≤ e^δ s(m)` for `δ ≥ 0`, and `s(m) ≤ e⁻ᵐ`. -/
theorem lemma1_F2 (m : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sig (m - δ) ≤ exp δ * sig m ∧ sig m ≤ exp (-m) :=
  ⟨sig_sub_le m hδ, sig_le_exp_neg m⟩

/-- **Lemma 1 (F3).** `s((1 - ρ)m) ≤ s(m)^{1-ρ}` for `ρ ∈ [0, 1]`. -/
theorem lemma1_F3 (m : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    sig ((1 - ρ) * m) ≤ sig m ^ (1 - ρ) :=
  sig_shrink_le m h0 h1

/-- **Lemma 1 (F4), scalar part.** `s' = -s(1 - s)` and `|s''| ≤ s`; `ℓ' = -s` and
`ℓ'' = s(1 - s) ≤ s`. -/
theorem lemma1_F4 (m : ℝ) :
    HasDerivAt sig (-(sig m * (1 - sig m))) m ∧
    HasDerivAt (fun x => -(sig x * (1 - sig x))) (sigdd m) m ∧ |sigdd m| ≤ sig m ∧
    HasDerivAt ell (-sig m) m ∧
    HasDerivAt (fun x => -sig x) (sig m * (1 - sig m)) m ∧ sig m * (1 - sig m) ≤ sig m :=
  ⟨hasDerivAt_sig m, hasDerivAt_sigd m, abs_sigdd_le m, hasDerivAt_ell m,
    hasDerivAt_neg_sig m, ell_dd_le m⟩

/-- **Lemma 1 (F4), `∇²F ⪯ (λ + G) I`**, along every line: for `φ(s) = F(w + s h)`,
`φ''(t) ≤ (λ + G(w + t h)) ‖h‖²`. -/
theorem lemma1_F4_hessian (z : Fin n → E) (hz : ∀ i, ‖z i‖ ≤ 1) (lam : ℝ) (w h : E) (t : ℝ) :
    deriv (deriv fun s : ℝ => F z lam (w + s • h)) t ≤ (lam + G z (w + t • h)) * ‖h‖ ^ 2 :=
  hessian_le z hz lam w h t

end Lemma1

section Lemma6

/-- **Lemma 6 (stable set)**, (i) and (ii), under (K1), (K2) and (K4). -/
theorem lemma6' {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {η lam : ℝ}
    (hη : 1 ≤ η) (hlam : 0 < lam)
    (hK1 : η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)))
    (hK2 : η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16)
    (hK4 : η * lam * log (16 / γ ^ 2) ≤ log 2)
    (w : E) (hw : P z η w ≤ theta0 γ η n) :
    P z η (gdStep z η lam w) ≤ theta0 γ η n ∧
      F z lam (gdStep z η lam w) ≤ F z lam w - η / 2 * ‖gradF z lam w‖ ^ 2 :=
  lemma6 hd hη hlam hK1 hK2 hK4 w hw

/-- **Lemma 6, consequences.** Once `P(w_{t₀}) ≤ θ₀`, the trajectory stays in the stable set,
`F` is non-increasing, `F - F*` contracts by `1 - ηλ`, and `w_t` converges to the minimizer. -/
theorem lemma6_consequences [CompleteSpace E] {z : Fin n → E} {γ : ℝ} {e₁ : E}
    (hd : Separable z γ e₁) {η lam : ℝ} (hη : 1 ≤ η) (hlam : 0 < lam)
    (hK1 : η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)))
    (hK2 : η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16)
    (hK4 : η * lam * log (16 / γ ^ 2) ≤ log 2)
    (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (t₀ : ℕ)
    (h0 : P z η (w t₀) ≤ theta0 γ η n) :
    (∀ t, t₀ ≤ t → P z η (w t) ≤ theta0 γ η n) ∧
    (∀ t, t₀ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
    (∀ t, t₀ ≤ t → F z lam (w (t + 1)) - Fstar z lam ≤
        (1 - η * lam) * (F z lam (w t) - Fstar z lam)) ∧
    ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) :=
  lemma6_trajectory hd hη hlam hK1 hK2 hK4 w hw t₀ h0

/-- The minimizer `w_λ` is unique. -/
theorem minimizer_unique' {z : Fin n → E} {lam : ℝ} (hlam : 0 < lam) {x y : E}
    (hx : ∀ u, F z lam x ≤ F z lam u) (hy : ∀ u, F z lam y ≤ F z lam u) : x = y :=
  minimizer_unique hlam hx hy

end Lemma6

section Lemma8

/-- **Lemma 8, inequality (8)**, for every `R > 0`. -/
theorem lemma8_eq8 {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {η lam R : ℝ}
    (hη : 1 ≤ η) (hlam : 0 ≤ lam) (hρ1 : η * lam ≤ 1) (hR : 0 < R) (w : E)
    (hout : theta0 γ η n < P z η w) :
    ‖gdStep z η lam w - (R / γ) • e₁‖ ^ 2 ≤ ‖w - (R / γ) • e₁‖ ^ 2
      - 2 * P z η w * (R - log (η / theta0 γ η n) - η / 2) - η * lam * ‖w‖ ^ 2
      + 2 * (η * lam) * (R / γ + η) * ‖w‖ :=
  lemma8_ineq hd hη hlam hρ1 hR w hout

/-- **Lemma 8 (a)–(c)**, large stepsizes: `ρ ≤ 1/2` and `2 ln(η/θ₀) ≤ η`. -/
theorem lemma8_abc {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {η lam : ℝ}
    (hη : 1 ≤ η) (hlam : 0 < lam) (hρ : η * lam ≤ 1 / 2) (hlog : 2 * log (η / theta0 γ η n) ≤ η)
    (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    -- (a)
    (∀ t, theta0 γ η n < P z η (w t) →
      196 * η ^ 2 / γ ^ 2 < ‖w t - (2 * η / γ) • e₁‖ ^ 2 →
      ‖w (t + 1) - (2 * η / γ) • e₁‖ ^ 2 ≤ (1 - η * lam / 3) * ‖w t - (2 * η / γ) • e₁‖ ^ 2) ∧
    -- (b)
    (∃ T : ℕ, (T : ℝ) ≤ 1 + 6 / (η * lam) * max 0 (log (γ * ‖w 0‖ / (12 * η))) ∧
      (‖w T - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2 ∨ P z η (w T) ≤ theta0 γ η n) ∧
      (∀ t < T, 196 * η ^ 2 / γ ^ 2 < ‖w t - (2 * η / γ) • e₁‖ ^ 2 ∧
        theta0 γ η n < P z η (w t)) ∧
      (∀ t ≤ T, ‖w t - (2 * η / γ) • e₁‖ ^ 2 ≤ ‖w 0 - (2 * η / γ) • e₁‖ ^ 2)) ∧
    -- (c)
    (∀ t₀ t, ‖w t₀ - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2 → t₀ ≤ t →
      (∀ s, t₀ ≤ s → s < t → theta0 γ η n < P z η (w s)) →
      ‖w t - (2 * η / γ) • e₁‖ ^ 2 ≤ 201 * η ^ 2 / γ ^ 2 ∧ ‖w t‖ ≤ 17 * η / γ) :=
  lemma8_large hd hη hlam hρ hlog w hw

/-- **Lemma 8 (d)**, moderate stepsizes. -/
theorem lemma8_d {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {η lam : ℝ}
    (hη : 1 ≤ η) (hlam : 0 ≤ lam)
    (hcond : lam * ((η + log (η / theta0 γ η n)) / γ + η) ^ 2 ≤ theta0 γ η n / 2)
    (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ t : ℕ, (t : ℝ) ≤ 2 * ‖w 0 - ((η + log (η / theta0 γ η n)) / γ) • e₁‖ ^ 2 /
        (η * theta0 γ η n) ∧ P z η (w t) ≤ theta0 γ η n :=
  lemma8_moderate hd hη hlam hcond w hw

end Lemma8

/-- **Lemma 9 (entry in two dimensions)**, under (K1)–(K3), from every initialization. -/
theorem lemma9' {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁) {η lam : ℝ}
    (hη : (n : ℝ) ≤ η) (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n)
    (hK1 : η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)))
    (hK2 : η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16)
    (hK3 : η * lam * Kstar γ n ≤ γ ^ 2 / 4)
    (w : ℕ → E2) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ t, P z η (w t) ≤ theta0 γ η n :=
  lemma9 hd hη hlam hlam0 hK1 hK2 hK3 w hw

/-- **Theorem 2.** In `ℝ²`, for `0 < λ ≤ λ₀` and `0 < η ≤ c_λ/(λ ln(1/λ))`, GD converges to the
minimizer from every initialization, and `F(w_t)` is eventually non-increasing. -/
theorem theorem2' {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁) {η lam : ℝ}
    (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hη : 0 < η)
    (hηmax : η ≤ clam γ n lam / (lam * log (1 / lam)))
    (w : ℕ → E2) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ wstar : E2, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) ∧
      ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t) :=
  theorem2 hd hlam hlam0 hη hηmax w hw

/-- **Theorem 3.** In `ℝ²`, with `ln(1/λ) ≥ γ² K_*/64`, `η = c₀/(λ ln(1/λ))` and `w₀ = 0`,
`F(w_t) - F* ≤ ε` for every `t ≥ (2000/γ⁴) Λ (Λ + ln(1/ε))`, `Λ = ln(1/λ)`. -/
theorem theorem3' {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁) {lam : ℝ}
    (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hΛK : γ ^ 2 * Kstar γ n / 64 ≤ log (1 / lam))
    {η : ℝ} (hηdef : η = c0 γ / (lam * log (1 / lam)))
    (w : ℕ → E2) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (hw0 : w 0 = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : ℕ)
    (ht : 2000 / γ ^ 4 * log (1 / lam) * (log (1 / lam) + log (1 / ε)) ≤ t) :
    F z lam (w t) - Fstar z lam ≤ ε :=
  theorem3 hd hlam hlam0 hΛK hηdef w hw hw0 hε0 hε1 t ht

/-! ## Part 3. Section 7: Lemmas 11 and 12 -/

/-- **Lemma 11.** For every auxiliary process with parameters `(m, μ, c, Q, E)` (hypotheses
(A1)–(A3), structure `AuxProcess`) and `B ≥ B₀`, (A4) gives `T ≤ C (1 + ln B)^{r-1}`. The
constants do not depend on the space. -/
theorem lemma11' (m : ℕ) (μ cl Q Eb : ℝ) :
    ∃ C B0 εs : ℝ, 0 < εs ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (p : AuxProcess E m μ cl Q Eb), B0 ≤ p.B → p.ρ * p.T ≤ 1 / 2 →
      p.ρ * (1 + log p.B) ^ (max 1 (finrank ℝ (Submodule.span ℝ (Set.range p.y)) - 2)) ≤ εs →
      (p.T : ℝ) ≤ C * (1 + log p.B) ^ (finrank ℝ (Submodule.span ℝ (Set.range p.y)) - 1) :=
  lemma11 m μ cl Q Eb

/-- **Lemma 12 (counting blocks).** `t_b - t_a ≤ N (ℓ_* + 1)` with
`N = 1 + (280n/γ²) ln(17η/(γA))` and `ℓ_* = C_b (1 + ln B)^{r-2}`, under the hypotheses of the
lemma (structure `Traj.L12`). -/
theorem lemma12' (n : ℕ) (γ : ℝ) : ∃ Cb B0 εs : ℝ, 0 ≤ Cb ∧ 0 < εs ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Traj E n),
      g.γ = γ → 2 ≤ g.r → B0 ≤ g.B →
      g.ρ * (1 + log g.B) ^ (max 1 (g.r - 3)) ≤ εs →
      g.ρ * (Cb * (1 + log g.B) ^ (g.r - 2)) ≤ γ ^ 2 / (272 * n) →
      ∀ (T ta tb : ℕ) (A : ℝ), g.L12 T ta tb A →
      ((tb - ta : ℕ) : ℝ) ≤ (1 + 280 * n / γ ^ 2 * log (17 * g.η / (γ * A))) *
        (Cb * (1 + log g.B) ^ (g.r - 2) + 1) :=
  lemma12 n γ

/-! ## Part 4. Theorem 4, Corollary 5 and Proposition 13 -/

/-- **Theorem 4 (entry from every initialization, rank `r`).** The first entry time `τ` into
the stable set satisfies `τ ≤ t₁ + C♯ Λ (1 + ln B)^{r-2}`, with `B = η/n`; afterwards `F` is
non-increasing and `w_t` converges to the minimizer. -/
theorem theorem4' (n : ℕ) (γ : ℝ) (r : ℕ) (hn : 0 < n) (hγ : 0 < γ) :
    ∃ ηs cs Cs : ℝ, (n : ℝ) ≤ ηs ∧ 256 / γ ^ 2 ≤ ηs ∧ 0 < cs ∧ cs ≤ c0 γ ∧ 0 ≤ Cs ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) = r →
      ∀ lam η : ℝ, 0 < lam → lam ≤ lam0 γ n → ηs ≤ η →
      η * lam * log (1 / lam) ^ (max 1 (r - 2)) ≤ cs →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
      ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
          Cs * log (1 / lam) * (1 + log (η / n)) ^ (r - 2) ∧
        P z η (w τ) ≤ theta0 γ η n ∧ (∀ t < τ, theta0 γ η n < P z η (w t)) ∧
        (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) :=
  theorem4 n γ r hn hγ

/-- **Corollary 5 (rank at most three).** Convergence from every initialization for
`η♯₃ ≤ η ≤ c♯₃/(λ ln(1/λ))`, and for every `0 < η ≤ c♯₃/(λ ln(1/λ))` when `λ ≤ λ₁`; and the
rate `F(w_t) - F* ≤ ε` for `t ≥ K Λ (Λ + ln(1/ε) + ln(2 + ‖w₀‖))` at the largest stepsize. -/
theorem corollary5' (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) :
    ∃ η3 c3 K : ℝ, (n : ℝ) ≤ η3 ∧ 0 < c3 ∧ c3 ≤ c0 γ ∧ 0 ≤ K ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) ≤ 3 →
      ∀ lam : ℝ, 0 < lam → lam ≤ lam0 γ n →
      (∀ η : ℝ, 0 < η → η ≤ c3 / (lam * log (1 / lam)) →
        (η3 ≤ η ∨ lam ≤ γ ^ 4 / (288 * n * η3 ^ 2)) →
        ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar)) ∧
      (η3 ≤ c3 / (lam * log (1 / lam)) →
        ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z (c3 / (lam * log (1 / lam))) lam (w t)) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ,
          K * log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t →
          F z lam (w t) - Fstar z lam ≤ ε) :=
  corollary5_full n γ hn hγ

/-- **Corollary 5 in `ℝ³`**, with no hypothesis on the rank. -/
theorem corollary5_R3 (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) :
    ∃ η3 c3 K : ℝ, (n : ℝ) ≤ η3 ∧ 0 < c3 ∧ c3 ≤ c0 γ ∧ 0 ≤ K ∧
    ∀ (z : Fin n → EuclideanSpace ℝ (Fin 3)) (e₁ : EuclideanSpace ℝ (Fin 3)),
      Separable z γ e₁ → ∀ lam : ℝ, 0 < lam → lam ≤ lam0 γ n →
      (∀ η : ℝ, 0 < η → η ≤ c3 / (lam * log (1 / lam)) →
        (η3 ≤ η ∨ lam ≤ γ ^ 4 / (288 * n * η3 ^ 2)) →
        ∀ w : ℕ → EuclideanSpace ℝ (Fin 3), (∀ t, w (t + 1) = gdStep z η lam (w t)) →
        ∃ wstar, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar)) ∧
      (η3 ≤ c3 / (lam * log (1 / lam)) →
        ∀ w : ℕ → EuclideanSpace ℝ (Fin 3),
          (∀ t, w (t + 1) = gdStep z (c3 / (lam * log (1 / lam))) lam (w t)) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ,
          K * log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t →
          F z lam (w t) - Fstar z lam ≤ ε) :=
  corollary5_dim3 n γ hn hγ

/-- **Remark 16 (higher rank).** For data of rank `r ≥ 3` and `k = r - 2`, at the stepsize
`η = c♯_r/(λ Λ^k) ≥ η♯_r`, `F(w_t) - F* ≤ ε` for `t ≥ K Λ^k (Λ + ln(1/ε) + ln(2 + ‖w₀‖))`,
from every initialization. -/
theorem remark16 (n : ℕ) (γ : ℝ) (r : ℕ) (hn : 0 < n) (hγ : 0 < γ) (hr : 3 ≤ r) :
    ∃ ηs cs K : ℝ, (n : ℝ) ≤ ηs ∧ 0 < cs ∧ cs ≤ c0 γ ∧ 0 ≤ K ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) = r →
      ∀ lam : ℝ, 0 < lam → lam ≤ lam0 γ n →
      ηs ≤ cs / (lam * log (1 / lam) ^ (r - 2)) →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z (cs / (lam * log (1 / lam) ^ (r - 2))) lam (w t)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ,
        K * log (1 / lam) ^ (r - 2) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t →
        F z lam (w t) - Fstar z lam ≤ ε :=
  remark_highrank n γ r hn hγ hr

/-- **Proposition 13 (explicit constants for rank at most three).** Theorem 4 holds for every
`r ≤ 3` with `η♯ = 16384n²/γ⁴`, `c♯ = γ⁸/(10⁸ n (1 + ln n) ℓ_γ)` and
`C♯ = 1.1·10⁸ n (1 + ln n) ℓ_γ/γ⁸`, and Corollary 5 holds with these constants,
`λ₁ = γ⁴/(288 n (η♯₃)²) ≥ γ¹²/(8·10¹⁰ n⁵)` and `K = max{0, Krate γ c♯₃ C♯₃}`. -/
theorem proposition13' (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (n : ℝ) ≤ ηs3 n γ ∧ 0 < cs3 n γ ∧ cs3 n γ ≤ c0 γ ∧ 0 ≤ Cs3 n γ ∧
    γ ^ 12 / (80000000000 * n ^ 5) ≤ γ ^ 4 / (288 * n * ηs3 n γ ^ 2) ∧
    (∀ r : ℕ, r ≤ 3 →
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
        finrank ℝ (Submodule.span ℝ (Set.range z)) = r →
        ∀ lam η : ℝ, 0 < lam → lam ≤ lam0 γ n → ηs3 n γ ≤ η →
        η * lam * log (1 / lam) ^ (max 1 (r - 2)) ≤ cs3 n γ →
        ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
        ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
            Cs3 n γ * log (1 / lam) * (1 + log (η / n)) ^ (r - 2) ∧
          P z η (w τ) ≤ theta0 γ η n ∧ (∀ t < τ, theta0 γ η n < P z η (w t)) ∧
          (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
          ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar)) ∧
    (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) ≤ 3 →
      ∀ lam : ℝ, 0 < lam → lam ≤ lam0 γ n →
      (∀ η : ℝ, 0 < η → η ≤ cs3 n γ / (lam * log (1 / lam)) →
        (ηs3 n γ ≤ η ∨ lam ≤ γ ^ 4 / (288 * n * ηs3 n γ ^ 2)) →
        ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar)) ∧
      (ηs3 n γ ≤ cs3 n γ / (lam * log (1 / lam)) →
        ∀ w : ℕ → E,
          (∀ t, w (t + 1) = gdStep z (cs3 n γ / (lam * log (1 / lam))) lam (w t)) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ,
          max 0 (Krate γ (cs3 n γ) (Cs3 n γ)) * log (1 / lam) *
            (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t →
          F z lam (w t) - Fstar z lam ≤ ε)) :=
  proposition13 n γ hn hγ hγ1

end LogReg.Paper
