/-
Lemma 6 of the paper, in the form stated there, including the "Consequences" paragraph:
invariance along the GD trajectory, monotonicity of `F`, the linear rate, and convergence
to the minimizer. Also: `gradF` is the Fréchet gradient of `F`.
-/
import LogReg.StableSet

open Real Set Finset Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {z : Fin n → E}

/-! ### `gradF` is the gradient of `F` -/

/-- The derivative of `F` at `w` is `u ↦ ⟪∇F(w), u⟫`, with `∇F = gradF`. -/
theorem hasFDerivAt_F (lam : ℝ) (w : E) :
    HasFDerivAt (F z lam) (innerSL ℝ (gradF z lam w)) w := by
  have hi : ∀ i, HasFDerivAt (fun x => ell ⟪z i, x⟫)
      ((-sig ⟪z i, w⟫) • innerSL ℝ (z i)) w := fun i =>
    (hasDerivAt_ell ⟪z i, w⟫).comp_hasFDerivAt w (innerSL ℝ (z i)).hasFDerivAt
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i).const_mul (1 / n : ℝ)
  have hnorm : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ w) w :=
    hasStrictFDerivAt_norm_sq w |>.hasFDerivAt
  have hF := hsum.add (hnorm.const_mul (lam / 2))
  convert hF using 1
  · funext u; rfl
  · ext u
    simp [gradF, Finset.mul_sum]
    ring

/-- The same statement with Mathlib's `gradient` (in a complete space). -/
theorem hasGradientAt_F [CompleteSpace E] (lam : ℝ) (w : E) :
    HasGradientAt (F z lam) (gradF z lam w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_F lam w
  ext u
  simp [InnerProductSpace.toDual_apply_apply]

theorem gdStep_eq_gradient [CompleteSpace E] (η lam : ℝ) (w : E) :
    gdStep z η lam w = w - η • gradient (F z lam) w := by
  rw [(hasGradientAt_F lam w).gradient]; rfl

/-! ### Strong convexity -/

lemma continuous_F (lam : ℝ) : Continuous (F z lam) := by
  unfold F
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_ell.comp (continuous_const.inner continuous_id))).add
    (continuous_const.mul (continuous_norm.pow 2))

lemma F_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (w : E) : 0 ≤ F z lam w := by
  unfold F
  have : 0 ≤ ∑ i, ell ⟪z i, w⟫ := Finset.sum_nonneg fun i _ => (ell_pos _).le
  positivity

/-- `F(y) ≥ F(w) + ⟪∇F(w), y - w⟫ + (λ/2)‖y - w‖²`. -/
lemma F_lower (lam : ℝ) (w y : E) :
    F z lam w + ⟪gradF z lam w, y - w⟫ + lam / 2 * ‖y - w‖ ^ 2 ≤ F z lam y := by
  have hy : y = w + (y - w) := by abel
  have hterm : ∀ k, ell ⟪z k, w⟫ - sig ⟪z k, w⟫ * ⟪z k, y - w⟫ ≤ ell ⟪z k, y⟫ := by
    intro k
    have := ell_tangent_le ⟪z k, w⟫ ⟪z k, y - w⟫
    rwa [← inner_add_right, ← hy] at this
  have hn : (0 : ℝ) ≤ 1 / n := by positivity
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    hterm k) hn
  have hg : ⟪gradF z lam w, y - w⟫ = lam * ⟪w, y - w⟫
      - 1 / n * ∑ i, sig ⟪z i, w⟫ * ⟪z i, y - w⟫ := by
    rw [gradF, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
    congr 2
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have hnorm : ‖y‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, y - w⟫ + ‖y - w‖ ^ 2 := by
    conv_lhs => rw [hy]
    exact norm_add_sq_real _ _
  unfold F
  rw [hg, hnorm]
  rw [Finset.sum_sub_distrib, mul_sub] at hsum
  nlinarith

/-- The optimal value `F* = inf F`. -/
noncomputable def Fstar (z : Fin n → E) (lam : ℝ) : ℝ := ⨅ y : E, F z lam y

lemma Fstar_le {lam : ℝ} (hlam : 0 ≤ lam) (y : E) : Fstar z lam ≤ F z lam y :=
  ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact F_nonneg hlam x⟩ y

/-- Polyak–Łojasiewicz inequality: `‖∇F(w)‖² ≥ 2λ (F(w) - F*)`. -/
lemma PL {lam : ℝ} (hlam : 0 < lam) (w : E) :
    2 * lam * (F z lam w - Fstar z lam) ≤ ‖gradF z lam w‖ ^ 2 := by
  have key : F z lam w - ‖gradF z lam w‖ ^ 2 / (2 * lam) ≤ Fstar z lam := by
    apply le_ciInf
    intro y
    have h1 := F_lower (z := z) lam w y
    have h2 : -(‖gradF z lam w‖ * ‖y - w‖) ≤ ⟪gradF z lam w, y - w⟫ := by
      have := abs_real_inner_le_norm (gradF z lam w) (y - w)
      linarith [neg_abs_le ⟪gradF z lam w, y - w⟫]
    have h3 : ‖gradF z lam w‖ * ‖y - w‖ ≤
        ‖gradF z lam w‖ ^ 2 / (2 * lam) + lam / 2 * ‖y - w‖ ^ 2 := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (lam * ‖y - w‖ - ‖gradF z lam w‖)]
    linarith
  have := mul_le_mul_of_nonneg_left (show F z lam w - Fstar z lam ≤
    ‖gradF z lam w‖ ^ 2 / (2 * lam) by linarith) (by positivity : (0 : ℝ) ≤ 2 * lam)
  rwa [mul_div_cancel₀ _ (by positivity)] at this

/-- Strong convexity, midpoint form: `(λ/4)‖x - y‖² ≤ (F x - F*) + (F y - F*)`. -/
lemma dist_sq_le {lam : ℝ} (hlam : 0 ≤ lam) (x y : E) :
    lam / 4 * ‖x - y‖ ^ 2 ≤ (F z lam x - Fstar z lam) + (F z lam y - Fstar z lam) := by
  set m : E := (1 / 2 : ℝ) • (x + y)
  have hx : x - m = (1 / 2 : ℝ) • (x - y) := by
    simp only [m, smul_add, smul_sub]; module
  have hy : y - m = -((1 / 2 : ℝ) • (x - y)) := by
    simp only [m, smul_add, smul_sub]; module
  have h1 := F_lower (z := z) lam m x
  have h2 := F_lower (z := z) lam m y
  rw [hx] at h1
  rw [hy, inner_neg_right, norm_neg] at h2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow] at h1 h2
  have := Fstar_le (z := z) hlam m
  nlinarith

/-- The minimizer is unique (`w_λ` is well defined). -/
lemma minimizer_unique {lam : ℝ} (hlam : 0 < lam) {x y : E}
    (hx : ∀ u, F z lam x ≤ F z lam u) (hy : ∀ u, F z lam y ≤ F z lam u) : x = y := by
  have hFx : F z lam x = Fstar z lam :=
    le_antisymm (le_ciInf hx) (Fstar_le hlam.le x)
  have hFy : F z lam y = Fstar z lam :=
    le_antisymm (le_ciInf hy) (Fstar_le hlam.le y)
  have := dist_sq_le (z := z) hlam.le x y
  rw [hFx, hFy, sub_self, add_zero] at this
  have : ‖x - y‖ ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **Convergence from a descent inequality.** If `F(w_{t+1}) ≤ F(w_t) - (η/2)‖∇F(w_t)‖²` for
all `t ≥ t₀`, then `F(w_t)` is non-increasing from `t₀`, it converges linearly with factor
`1 - ηλ`, and `w_t` converges to a minimizer of `F`. -/
theorem converges_of_descent [CompleteSpace E] {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (hρ1 : η * lam ≤ 1) (w : ℕ → E) (t₀ : ℕ)
    (hdesc : ∀ t, t₀ ≤ t → F z lam (w (t + 1)) ≤
      F z lam (w t) - η / 2 * ‖gradF z lam (w t)‖ ^ 2) :
    (∀ t, t₀ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
    (∀ t, t₀ ≤ t → F z lam (w (t + 1)) - Fstar z lam ≤
        (1 - η * lam) * (F z lam (w t) - Fstar z lam)) ∧
    ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  have hmono : ∀ t, t₀ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t) := by
    intro t ht
    have := hdesc t ht
    have : 0 ≤ η / 2 * ‖gradF z lam (w t)‖ ^ 2 := by positivity
    linarith
  have hrate : ∀ t, t₀ ≤ t → F z lam (w (t + 1)) - Fstar z lam ≤
      (1 - η * lam) * (F z lam (w t) - Fstar z lam) := by
    intro t ht
    have h1 := hdesc t ht
    have h2 := PL (z := z) hlam (w t)
    have : η / 2 * (2 * lam * (F z lam (w t) - Fstar z lam)) ≤
        η / 2 * ‖gradF z lam (w t)‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  refine ⟨hmono, hrate, ?_⟩
  -- convergence of the shifted sequence
  set ρ := η * lam with hρ
  have hρ0 : 0 < ρ := mul_pos hη hlam
  set u : ℕ → E := fun k => w (t₀ + k) with hu
  set e : ℕ → ℝ := fun k => F z lam (u k) - Fstar z lam with he
  have he0 : ∀ k, 0 ≤ e k := fun k => by simp only [he]; linarith [Fstar_le (z := z) hlam.le (u k)]
  have hepow : ∀ k, e k ≤ (1 - ρ) ^ k * e 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hrate (t₀ + k) (Nat.le_add_right _ _)
      simp only [he, hu] at ih ⊢
      rw [show t₀ + (k + 1) = t₀ + k + 1 by ring]
      calc F z lam (w (t₀ + k + 1)) - Fstar z lam ≤ (1 - ρ) * (F z lam (w (t₀ + k))
            - Fstar z lam) := this
        _ ≤ (1 - ρ) * ((1 - ρ) ^ k * (F z lam (w (t₀ + 0)) - Fstar z lam)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring
  have heanti : ∀ k l, k ≤ l → e l ≤ e k := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact le_refl _
    | succ l _ ih =>
      have := hmono (t₀ + l) (Nat.le_add_right _ _)
      simp only [he, hu] at ih ⊢
      rw [show t₀ + (l + 1) = t₀ + l + 1 by ring]
      linarith
  have hlim0 : Tendsto (fun k => (1 - ρ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  set b : ℕ → ℝ := fun N => sqrt (8 / lam * e 0 * (1 - ρ) ^ N) with hb
  have hbt : Tendsto b atTop (𝓝 0) := by
    have := (hlim0.const_mul (8 / lam * e 0)).sqrt
    simpa [hb] using this
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 b ?_ hbt
    intro k l N hk hl
    rw [dist_eq_norm]
    have h1 := dist_sq_le (z := z) hlam.le (u k) (u l)
    have h2 : e k + e l ≤ 2 * ((1 - ρ) ^ N * e 0) := by
      have := heanti N k hk; have := heanti N l hl; have := hepow N; linarith
    have h3 : ‖u k - u l‖ ^ 2 ≤ 8 / lam * e 0 * (1 - ρ) ^ N := by
      have : lam / 4 * ‖u k - u l‖ ^ 2 ≤ 2 * ((1 - ρ) ^ N * e 0) := by
        simp only [he] at h2; linarith
      rw [show 8 / lam * e 0 * (1 - ρ) ^ N = (2 * ((1 - ρ) ^ N * e 0)) / (lam / 4) by
        field_simp; ring]
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc ‖u k - u l‖ = |‖u k - u l‖| := (abs_of_nonneg (norm_nonneg _)).symm
      _ ≤ b N := Real.abs_le_sqrt h3
  obtain ⟨wstar, hws⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hFlim : Tendsto (fun k => F z lam (u k)) atTop (𝓝 (F z lam wstar)) :=
    ((continuous_F lam).tendsto wstar).comp hws
  have hFlim' : Tendsto (fun k => F z lam (u k)) atTop (𝓝 (Fstar z lam)) := by
    have hel : Tendsto e atTop (𝓝 0) := by
      refine squeeze_zero he0 hepow ?_
      simpa using hlim0.mul_const (e 0)
    have := hel.add_const (Fstar z lam)
    simpa [he] using this
  have hFeq : F z lam wstar = Fstar z lam := tendsto_nhds_unique hFlim hFlim'
  refine ⟨wstar, fun y => hFeq ▸ Fstar_le hlam.le y, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat t₀]
  simpa [hu, add_comm] using hws

/-! ### Lemma 6 along a trajectory -/

namespace StableHyp

variable {γ : ℝ} {e₁ : E} {η lam c θ : ℝ}

/-- **Lemma 6, consequences.** Once `P(w_{t₀}) ≤ θ₀`, the bound holds forever, `F(w_t)` is
non-increasing, `F(w_{t+1}) - F* ≤ (1 - ηλ)(F(w_t) - F*)`, and `w_t` converges to a
minimizer of `F`. -/
theorem trajectory [CompleteSpace E] (h : StableHyp z γ e₁ η lam c θ) (hlam : 0 < lam)
    (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (t₀ : ℕ)
    (h0 : P z η (w t₀) ≤ θ) :
    (∀ t, t₀ ≤ t → P z η (w t) ≤ θ) ∧
    (∀ t, t₀ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
    (∀ t, t₀ ≤ t → F z lam (w (t + 1)) - Fstar z lam ≤
        (1 - η * lam) * (F z lam (w t) - Fstar z lam)) ∧
    ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  have hinv : ∀ t, t₀ ≤ t → P z η (w t) ≤ θ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact h0
    | succ t _ ih => rw [hw]; exact h.invariant ih
  have hdesc : ∀ t, t₀ ≤ t → F z lam (w (t + 1)) ≤
      F z lam (w t) - η / 2 * ‖gradF z lam (w t)‖ ^ 2 := by
    intro t ht; rw [hw]; exact h.descent (hinv t ht)
  obtain ⟨hmono, hrate, hconv⟩ :=
    converges_of_descent h.eta_pos hlam h.rho_le_one w t₀ hdesc
  exact ⟨hinv, hmono, hrate, hconv⟩

end StableHyp

/-! ### Lemma 6 as stated in the paper -/

/-- **Lemma 6 (Stable set).** Let `η ≥ 1`, `λ > 0`, `ρ = ηλ`, `c = ηλ ln(1/λ)` and
`θ₀ = (γ²/16) min{1, η/n}`, and assume (K1), (K2) and (K4). If `P(w) ≤ θ₀`, then
(i) `P(w⁺) ≤ θ₀` and (ii) `F(w⁺) ≤ F(w) - (η/2)‖∇F(w)‖²`. -/
theorem lemma6 {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {η lam : ℝ} (hη : 1 ≤ η)
    (hlam : 0 < lam)
    (hK1 : η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)))
    (hK2 : η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16)
    (hK4 : η * lam * log (16 / γ ^ 2) ≤ log 2)
    (w : E) (hw : P z η w ≤ theta0 γ η n) :
    P z η (gdStep z η lam w) ≤ theta0 γ η n ∧
      F z lam (gdStep z η lam w) ≤ F z lam w - η / 2 * ‖gradF z lam w‖ ^ 2 := by
  have h : StableHyp z γ e₁ η lam (η * lam * log (1 / lam)) (theta0 γ η n) :=
    ⟨hd, hη, hlam.le, rfl, hK1, hK2, hK4⟩
  exact ⟨h.invariant hw, h.descent hw⟩

/-- **Lemma 6, consequences**, under the hypotheses of `lemma6`. -/
theorem lemma6_trajectory [CompleteSpace E] {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁)
    {η lam : ℝ} (hη : 1 ≤ η) (hlam : 0 < lam)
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
  StableHyp.trajectory ⟨hd, hη, hlam.le, rfl, hK1, hK2, hK4⟩ hlam w hw t₀ h0

end LogReg
