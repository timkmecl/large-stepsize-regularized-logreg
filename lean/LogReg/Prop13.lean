/-
**Proposition 13** (explicit constants for rank at most three).

For `r ≤ 3`, Theorem 4 and Corollary 5 hold with
`c♯₃ = γ⁸/(10⁸ n (1 + ln n) ℓ_γ)`, `C♯₃ = 1.1·10⁸ n (1 + ln n) ℓ_γ/γ⁸` and
`η♯₃ = 16384 n²/γ⁴`, where `ℓ_γ = ln(2010/γ⁴)`. Also `λ₁ = γ⁴/(288 n (η♯₃)²) ≥ γ¹²/(8·10¹⁰ n⁵)`.

* `theorem4_expl`: Theorem 4 for one rank `r ≤ 3`, with these constants. It applies
  `entry_bound` with `C_b = 1.8·10⁵ (1 + ln n) ℓ_γ/γ⁶`, `B₀ = 16384 n/γ⁴` and `ε_* = eps3`
  (Lemma 12 from `lemma12_expl`), and then Lemma 6 (`finish_entry`).
* `cor5_large_expl`, `corollary5_expl`: Corollary 5 with `η♯₃`, `c♯₃`, and the rate constant
  `K = max{0, Krate γ c♯₃ C♯₃}`.
* `proposition13`: everything in one statement; `corollary5_dim3_expl` for `ℝ³`.
-/
import LogReg.Prop13Aux
import LogReg.Cor5Rate

open Real Set Finset Module Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

universe u

/-- **Theorem 4 with the constants of Proposition 13**, for data of rank `r ≤ 3`. -/
theorem theorem4_expl {n : ℕ} {γ : ℝ} {r : ℕ} (hr3 : r ≤ 3)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {z : Fin n → E} {e₁ : E} (hd : Separable z γ e₁)
    (hr : finrank ℝ (Submodule.span ℝ (Set.range z)) = r)
    {lam η : ℝ} (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hη : ηs3 n γ ≤ η)
    (hc : η * lam * log (1 / lam) ^ (max 1 (r - 2)) ≤ cs3 n γ)
    {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
        Cs3 n γ * log (1 / lam) * (1 + log (η / n)) ^ (r - 2) ∧
      P z η (w τ) ≤ theta0 γ η n ∧ (∀ t < τ, theta0 γ η n < P z η (w t)) ∧
      (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
      ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hn : 1 ≤ n := hd.n_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hk : max 1 (r - 2) = 1 := by omega
  have hCb := Cb3_nonneg hn hγ hγ1
  obtain ⟨hB0, hBn, hBe, hB6⟩ := B_facts3 hn hγ hγ1 hη
  have hη_n : (n : ℝ) ≤ η := (n_le_ηs3 hn hγ hγ1).trans hη
  have hη256 : 256 / γ ^ 2 ≤ η := (le_ηs3 hn hγ hγ1).trans hη
  have hcs2 : cs3 n γ ≤ eps3 n γ / 2 ^ (max 1 (r - 2)) := by
    rw [hk, pow_one]; exact cs3_le_eps hn hγ hγ1
  have hcs3 : cs3 n γ ≤ γ ^ 2 / (272 * n * 2 ^ (r - 2) * (Cb3 n γ + 1)) := by
    refine (cs3_le_block hn hγ hγ1).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    have h2 : (2 : ℝ) ^ (r - 2) ≤ 2 := by
      calc (2 : ℝ) ^ (r - 2) ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 272 * n)
    exact mul_le_mul_of_nonneg_right h3 (by linarith)
  -- Lemma 12 with the explicit constants, for the trajectories of this data
  have H : ∀ (g : Traj E n), g.r = r → g.γ = γ → 2 ≤ g.r → Bexp n γ ≤ g.B →
      g.ρ * (1 + log g.B) ^ (max 1 (g.r - 3)) ≤ eps3 n γ →
      g.ρ * (Cb3 n γ * (1 + log g.B) ^ (g.r - 2)) ≤ γ ^ 2 / (272 * n) →
      ∀ (T ta tb : ℕ) (A : ℝ), g.L12 T ta tb A →
      ((tb - ta : ℕ) : ℝ) ≤ (1 + 280 * n / γ ^ 2 * log (17 * g.η / (γ * A))) *
        (Cb3 n γ * (1 + log g.B) ^ (g.r - 2) + 1) := by
    intro g hgr hgγ hr2 hB hε hρℓ T ta tb A h
    have h3 : g.r ≤ 3 := by omega
    have hε' : g.ρ * (1 + log g.B) ≤ eps3 n γ := by
      rwa [show max 1 (g.r - 3) = 1 by omega, pow_one] at hε
    rw [← hgγ] at hB hε' hρℓ ⊢
    exact g.lemma12_expl hn hr2 h3 hB hε' hρℓ h
  obtain ⟨τ, hτ, hP⟩ := entry_bound hd hr hCb H (cs3_le_4096 hn hγ hγ1) hcs2 hcs3
    hlam hlam0 hη_n hB0 hBn hBe hB6 hη256 hc hw
  -- `562 n (C_b + 1)/γ² ≤ C♯₃`
  have hlam1 : lam ≤ 1 := by
    have hlam32 : lam ≤ γ ^ 2 / 32 :=
      (hlam0.trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith))
    exact hlam32.trans (by nlinarith)
  have hΛ0 : 0 ≤ log (1 / lam) := log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
  have hL0 : 0 ≤ (1 + log (η / n)) ^ (r - 2) := by
    have : 0 ≤ log (η / n) := log_nonneg (by rw [le_div_iff₀ hn']; linarith)
    positivity
  have hτ' : (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
      Cs3 n γ * log (1 / lam) * (1 + log (η / n)) ^ (r - 2) := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Cs_le_Cs3 hn hγ hγ1) hΛ0) hL0
    linarith
  have hc0 : η * lam * log (1 / lam) ≤ c0 γ := by
    rw [hk, pow_one] at hc; exact hc.trans (cs3_le_c0 hn hγ hγ1)
  exact finish_entry hd hlam hlam0 hη_n hc0 hw hτ' hP

/-- **Corollary 5, large stepsizes, with the constants of Proposition 13.** -/
theorem cor5_large_expl {n : ℕ} {γ : ℝ} :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) ≤ 3 →
      ∀ lam η : ℝ, 0 < lam → lam ≤ lam0 γ n → ηs3 n γ ≤ η → η * lam * log (1 / lam) ≤ cs3 n γ →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
      ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
          Cs3 n γ * log (1 / lam) * (1 + log (η / n)) ∧
        P z η (w τ) ≤ theta0 γ η n ∧
        (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  intro E _ _ _ z e₁ hd hr3 lam η hlam hlam0 hη hc w hw
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hn : 1 ≤ n := hd.n_pos
  have hnη : (n : ℝ) ≤ η := (n_le_ηs3 hn hγ hγ1).trans hη
  exact thm4_transfer (r := finrank ℝ (Submodule.span ℝ (Set.range z))) hr3 le_rfl le_rfl le_rfl
    (fun E _ _ _ z e₁ hd hr lam η hlam hlam0 hη hc w hw =>
      theorem4_expl hr3 hd hr hlam hlam0 hη hc hw)
    E z e₁ hd rfl lam η hlam hlam0 hη hc hnη (Cs3_nonneg hn hγ hγ1) w hw

/-- **Corollary 5 with the constants of Proposition 13.** Let the data have rank at most three
and `0 < λ ≤ λ₀`. Every `η♯₃ ≤ η ≤ c♯₃/(λ ln(1/λ))` gives `w_t → w_λ` from every `w₀`, and if
`λ ≤ λ₁ = γ⁴/(288 n (η♯₃)²)`, so does every `0 < η ≤ c♯₃/(λ ln(1/λ))`. With
`η = c♯₃/(λ ln(1/λ)) ≥ η♯₃`, `F(w_t) - F* ≤ ε` for all
`t ≥ K Λ (Λ + ln(1/ε) + ln(2 + ‖w₀‖))`, with `K = max{0, Krate γ c♯₃ C♯₃}`. -/
theorem corollary5_expl (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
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
          F z lam (w t) - Fstar z lam ≤ ε) :=
  cor5_of_large hn hγ (n_le_ηs3 hn hγ hγ1) (le_ηs3 hn hγ hγ1) (cs3_pos hn hγ hγ1)
    (cs3_le_c0 hn hγ hγ1) (Cs3_nonneg hn hγ hγ1) cor5_large_expl

/-- **Proposition 13 (explicit constants for rank at most three).** For `n ≥ 1` and
`γ ∈ (0, 1]`, with `ℓ_γ = ln(2010/γ⁴)`,
`c♯₃ = γ⁸/(10⁸ n (1 + ln n) ℓ_γ)`, `C♯₃ = 1.1·10⁸ n (1 + ln n) ℓ_γ/γ⁸`, `η♯₃ = 16384 n²/γ⁴`:
* `η♯₃ ≥ n`, `0 < c♯₃ ≤ c₀`, `C♯₃ ≥ 0`, and `λ₁ = γ⁴/(288 n (η♯₃)²) ≥ γ¹²/(8·10¹⁰ n⁵)`;
* Theorem 4 holds with `η♯_r = η♯₃`, `c♯_r = c♯₃` and `C♯_r = C♯₃` for every `r ≤ 3`;
* Corollary 5 holds with `η♯₃`, `c♯₃` and `λ₁`, and its rate holds with
  `K = max{0, 1 + 2C♯₃ + (6 ln(513/γ⁴) + ln(290/γ²) + 10)/c♯₃}`. -/
theorem proposition13 (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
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
          F z lam (w t) - Fstar z lam ≤ ε)) := by
  have hn1 : 1 ≤ n := hn
  refine ⟨n_le_ηs3 hn1 hγ hγ1, cs3_pos hn1 hγ hγ1, cs3_le_c0 hn1 hγ hγ1, Cs3_nonneg hn1 hγ hγ1,
    lam1_ge hn1 hγ, ?_, corollary5_expl.{u} n γ hn hγ hγ1⟩
  intro r hr3 E _ _ _ z e₁ hd hr lam η hlam hlam0 hη hc w hw
  exact theorem4_expl hr3 hd hr hlam hlam0 hη hc hw

/-- **Proposition 13 for `ℝ³`**: Corollary 5 with the explicit constants, with no assumption
on the rank. -/
theorem corollary5_dim3_expl (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (z : Fin n → EuclideanSpace ℝ (Fin 3)) (e₁ : EuclideanSpace ℝ (Fin 3))
    (hd : Separable z γ e₁) (lam : ℝ) (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) :
    (∀ η : ℝ, 0 < η → η ≤ cs3 n γ / (lam * log (1 / lam)) →
      (ηs3 n γ ≤ η ∨ lam ≤ γ ^ 4 / (288 * n * ηs3 n γ ^ 2)) →
      ∀ w : ℕ → EuclideanSpace ℝ (Fin 3), (∀ t, w (t + 1) = gdStep z η lam (w t)) →
      ∃ wstar, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar)) ∧
    (ηs3 n γ ≤ cs3 n γ / (lam * log (1 / lam)) →
      ∀ w : ℕ → EuclideanSpace ℝ (Fin 3),
        (∀ t, w (t + 1) = gdStep z (cs3 n γ / (lam * log (1 / lam))) lam (w t)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ,
        max 0 (Krate γ (cs3 n γ) (Cs3 n γ)) * log (1 / lam) *
          (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t →
        F z lam (w t) - Fstar z lam ≤ ε) :=
  corollary5_expl.{0} n γ hn hγ hγ1 _ z e₁ hd
    ((Submodule.finrank_le _).trans (by simp)) lam hlam hlam0

end LogReg
