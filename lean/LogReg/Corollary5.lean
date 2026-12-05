/-
Section 7.4: **Corollary 5** (three dimensions; data of rank at most three).

* `cor5_large`: uniform constants `η♯_3 = max_r η♯_r ≥ max{n, 256/γ²}`,
  `c♯_3 = min_r c♯_r ∈ (0, c₀]`, `C♯_3 = Σ_r C♯_r` for all ranks `r ≤ 3` (over `r = 1, 2, 3`;
  rank zero is impossible), with the conclusion of Theorem 4 and `(1 + ln B)^{r-2} ≤ 1 + ln B`.
* `corollary5`: every `η♯_3 ≤ η ≤ c♯_3/(λΛ)` gives convergence from every `w₀`; if moreover
  `λ ≤ λ₁ = γ⁴/(288 n (η♯_3)²)`, every `0 < η ≤ c♯_3/(λΛ)` does.
-/
import LogReg.Theorem4

open Real Set Finset Module Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

universe u

/-- The conclusion of Theorem 4 for one rank `r ≤ 3`, transferred to uniform constants. -/
lemma thm4_transfer {n : ℕ} {γ : ℝ} {r : ℕ} (hr3 : r ≤ 3) {ηs cs Cs η3 c3 C3 : ℝ}
    (hηs : ηs ≤ η3) (hcs : c3 ≤ cs) (hCs : Cs ≤ C3)
    (H : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) = r →
      ∀ lam η : ℝ, 0 < lam → lam ≤ lam0 γ n → ηs ≤ η →
      η * lam * log (1 / lam) ^ (max 1 (r - 2)) ≤ cs →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
      ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
          Cs * log (1 / lam) * (1 + log (η / n)) ^ (r - 2) ∧
        P z η (w τ) ≤ theta0 γ η n ∧ (∀ t < τ, theta0 γ η n < P z η (w t)) ∧
        (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar))
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (z : Fin n → E) (e₁ : E) (hd : Separable z γ e₁)
    (hr : finrank ℝ (Submodule.span ℝ (Set.range z)) = r)
    (lam η : ℝ) (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hη : η3 ≤ η)
    (hc : η * lam * log (1 / lam) ≤ c3) (hnη : (n : ℝ) ≤ η) (hCs0 : 0 ≤ Cs)
    (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
        C3 * log (1 / lam) * (1 + log (η / n)) ∧
      P z η (w τ) ≤ theta0 γ η n ∧
      (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
      ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  have hk : max 1 (r - 2) = 1 := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hc' : η * lam * log (1 / lam) ^ (max 1 (r - 2)) ≤ cs := by
    rw [hk, pow_one]; exact hc.trans hcs
  obtain ⟨τ, hτ, hP, -, hmono, hconv⟩ := H E z e₁ hd hr lam η hlam hlam0 (hηs.trans hη) hc' w hw
  refine ⟨τ, hτ.trans ?_, hP, hmono, hconv⟩
  have hL1 : 1 ≤ 1 + log (η / n) := by
    have : 0 ≤ log (η / n) := log_nonneg (by rw [le_div_iff₀ hn']; linarith)
    linarith
  have hΛ0 : 0 ≤ log (1 / lam) := by
    have hlam1 : lam ≤ 1 := by
      have := hd.gamma_le_one; have := hd.gamma_pos
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hd.n_pos
      refine (hlam0.trans (min_le_left _ _)).trans ?_
      rw [div_le_one (by positivity)]; nlinarith
    exact log_nonneg (by rw [le_div_iff₀ hlam]; linarith)
  have hpow : (1 + log (η / n)) ^ (r - 2) ≤ 1 + log (η / n) := by
    calc (1 + log (η / n)) ^ (r - 2) ≤ (1 + log (η / n)) ^ 1 :=
          pow_le_pow_right₀ hL1 (by omega)
      _ = 1 + log (η / n) := pow_one _
  have h1 : Cs * log (1 / lam) * (1 + log (η / n)) ^ (r - 2) ≤
      Cs * log (1 / lam) * (1 + log (η / n)) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have h2 : Cs * log (1 / lam) * (1 + log (η / n)) ≤ C3 * log (1 / lam) * (1 + log (η / n)) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_right hCs hΛ0
  linarith

/-- **Corollary 5, large stepsizes.** Uniform constants for data of rank at most three. -/
theorem cor5_large (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) :
    ∃ η3 c3 C3 : ℝ, (n : ℝ) ≤ η3 ∧ 256 / γ ^ 2 ≤ η3 ∧ 0 < c3 ∧ c3 ≤ c0 γ ∧ 0 ≤ C3 ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) ≤ 3 →
      ∀ lam η : ℝ, 0 < lam → lam ≤ lam0 γ n → η3 ≤ η → η * lam * log (1 / lam) ≤ c3 →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
      ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
          C3 * log (1 / lam) * (1 + log (η / n)) ∧
        P z η (w τ) ≤ theta0 γ η n ∧
        (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  obtain ⟨η1, c1, C1, hη1n, h1256, hc1, hc10, hC1, H1⟩ := theorem4.{u} n γ 1 hn hγ
  obtain ⟨η2, c2, C2, hη2n, -, hc2, hc20, hC2, H2⟩ := theorem4.{u} n γ 2 hn hγ
  obtain ⟨η3', c3', C3', hη3n, -, hc3, hc30, hC3, H3⟩ := theorem4.{u} n γ 3 hn hγ
  refine ⟨max (max η1 η2) η3', min (min c1 c2) c3', C1 + C2 + C3',
    ?_, ?_, ?_, ?_, by positivity, ?_⟩
  · exact hη1n.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact h1256.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact lt_min (lt_min hc1 hc2) hc3
  · exact (min_le_right _ _).trans hc30
  intro E _ _ _ z e₁ hd hr3 lam η hlam hlam0 hη hc w hw
  have hnη : (n : ℝ) ≤ η := hη1n.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hη)
  have hr1 := rank_pos hd
  rcases (show finrank ℝ (Submodule.span ℝ (Set.range z)) = 1 ∨
      finrank ℝ (Submodule.span ℝ (Set.range z)) = 2 ∨
      finrank ℝ (Submodule.span ℝ (Set.range z)) = 3 by
        unfold dataSpan at hr1; omega) with h | h | h
  · exact thm4_transfer (r := 1) (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
      ((min_le_left _ _).trans (min_le_left _ _)) (by linarith) H1 E z e₁ hd h lam η hlam hlam0
      hη hc hnη hC1 w hw
  · exact thm4_transfer (r := 2) (by norm_num) ((le_max_right _ _).trans (le_max_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) (by linarith) H2 E z e₁ hd h lam η hlam hlam0
      hη hc hnη hC2 w hw
  · exact thm4_transfer (r := 3) (by norm_num) (le_max_right _ _)
      (min_le_right _ _) (by linarith) H3 E z e₁ hd h lam η hlam hlam0 hη hc hnη hC3 w hw

/-- The condition of Lemma 8 (d) for `1 ≤ η < η♯_3` when `λ ≤ λ₁ = γ⁴/(288 n (η♯_3)²)`. -/
lemma small_eta_condition {n : ℕ} {γ η lam η3 : ℝ} (hn : 0 < n) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hη1 : 1 ≤ η) (hη3 : η < η3) (hnη3 : (n : ℝ) ≤ η3) (h256 : 256 / γ ^ 2 ≤ η3)
    (hlam1 : lam ≤ γ ^ 4 / (288 * n * η3 ^ 2)) :
    lam * ((η + log (η / theta0 γ η n)) / γ + η) ^ 2 ≤ theta0 γ η n / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hη0 : 0 < η := by linarith
  have hη30 : 0 < η3 := by linarith
  -- `θ₀ ≥ γ²/(16n)` and `η/θ₀ ≤ 16 η₃/γ²`
  have hθlow : γ ^ 2 / (16 * n) ≤ theta0 γ η n := by
    unfold theta0
    have : 1 / (n : ℝ) ≤ min 1 (η / n) := by
      apply le_min
      · rw [div_le_one hn']; exact hn1
      · exact div_le_div_of_nonneg_right hη1 hn'.le
    have e : γ ^ 2 / (16 * n) = γ ^ 2 / 16 * (1 / n) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have hθpos : 0 < theta0 γ η n := lt_of_lt_of_le (by positivity) hθlow
  have hratio : η / theta0 γ η n ≤ η3 / (γ ^ 2 / 16) := by
    unfold theta0
    rcases le_total η n with h | h
    · rw [min_eq_right (by rw [div_le_one hn']; exact h)]
      have e : η / (γ ^ 2 / 16 * (η / n)) = n / (γ ^ 2 / 16) := by field_simp
      rw [e]; exact div_le_div_of_nonneg_right hnη3 (by positivity)
    · rw [min_eq_left (by rw [one_le_div hn']; exact h), mul_one]
      exact div_le_div_of_nonneg_right hη3.le (by positivity)
  have hlog0 : 0 ≤ log (η / theta0 γ η n) := by
    apply log_nonneg
    rw [le_div_iff₀ hθpos]
    have : theta0 γ η n ≤ γ ^ 2 / 16 := by
      unfold theta0
      exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
    have : γ ^ 2 / 16 ≤ 1 := by nlinarith
    linarith
  have hlog : log (η / theta0 γ η n) ≤ η3 / 2 := by
    have h1 := two_log_le hγ h256
    have h2 := log_le_log (by positivity) hratio
    linarith
  -- `R/γ + η ≤ 3η₃/γ`
  have hX0 : 0 ≤ (η + log (η / theta0 γ η n)) / γ + η := by positivity
  have hX : (η + log (η / theta0 γ η n)) / γ + η ≤ 3 * η3 / γ := by
    have h1 : (η + log (η / theta0 γ η n)) / γ ≤ 2 * η3 / γ :=
      div_le_div_of_nonneg_right (by linarith) hγ.le
    have h2 : η ≤ η3 / γ := by
      rw [le_div_iff₀ hγ]; nlinarith
    have e : 3 * η3 / γ = 2 * η3 / γ + η3 / γ := by ring
    linarith
  have hX2 : ((η + log (η / theta0 γ η n)) / γ + η) ^ 2 ≤ 9 * η3 ^ 2 / γ ^ 2 := by
    have := pow_le_pow_left₀ hX0 hX 2
    have e : (3 * η3 / γ) ^ 2 = 9 * η3 ^ 2 / γ ^ 2 := by ring
    linarith
  have h1 : lam * ((η + log (η / theta0 γ η n)) / γ + η) ^ 2 ≤
      γ ^ 4 / (288 * n * η3 ^ 2) * (9 * η3 ^ 2 / γ ^ 2) :=
    mul_le_mul hlam1 hX2 (sq_nonneg _) (by positivity)
  have e : γ ^ 4 / (288 * n * η3 ^ 2) * (9 * η3 ^ 2 / γ ^ 2) = γ ^ 2 / (16 * n) / 2 := by
    field_simp; ring
  linarith

/-- The convergence claims of Corollary 5, for given constants with the conclusion of
`cor5_large`. -/
theorem conv_of_large {n : ℕ} {γ : ℝ} (hn : 0 < n) (hγ : 0 < γ) {η3 c3 C3 : ℝ}
    (hη3n : (n : ℝ) ≤ η3) (h256 : 256 / γ ^ 2 ≤ η3) (hc30 : c3 ≤ c0 γ)
    (H : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) ≤ 3 →
      ∀ lam η : ℝ, 0 < lam → lam ≤ lam0 γ n → η3 ≤ η → η * lam * log (1 / lam) ≤ c3 →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
      ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
          C3 * log (1 / lam) * (1 + log (η / n)) ∧
        P z η (w τ) ≤ theta0 γ η n ∧
        (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar)) :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) ≤ 3 →
      ∀ lam η : ℝ, 0 < lam → lam ≤ lam0 γ n → 0 < η → η ≤ c3 / (lam * log (1 / lam)) →
      (η3 ≤ η ∨ lam ≤ γ ^ 4 / (288 * n * η3 ^ 2)) →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
      ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  intro E _ _ _ z e₁ hd hr3 lam η hlam hlam0 hη hηc hcase w hw
  have hγ1 := hd.gamma_le_one
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam32 : lam ≤ γ ^ 2 / 32 :=
    (hlam0.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have hΛ1 : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : lam ≤ 1 / 32 := hlam32.trans (by nlinarith)
    have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    linarith [exp_one_lt_d9]
  have hc : η * lam * log (1 / lam) ≤ c3 := by
    rw [le_div_iff₀ (by positivity)] at hηc; linarith
  have hc0 : η * lam * log (1 / lam) ≤ c0 γ := hc.trans hc30
  have hρ1 : η * lam ≤ 1 := by
    have : η * lam ≤ η * lam * log (1 / lam) := le_mul_of_one_le_right (by positivity) hΛ1
    have : c0 γ ≤ 1 := by
      unfold c0; rw [div_le_one (by norm_num)]
      have : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
      linarith
    linarith
  by_cases hbig : η3 ≤ η
  · obtain ⟨-, -, -, -, hconv⟩ := H E z e₁ hd hr3 lam η hlam hlam0 hbig hc w hw
    exact hconv
  push Not at hbig
  have hlam1 : lam ≤ γ ^ 4 / (288 * n * η3 ^ 2) := by
    rcases hcase with h | h
    · exact absurd h (not_le.2 hbig)
    · exact h
  rcases lt_or_ge η 1 with hη1 | hη1
  · -- `η < 1`: classical descent
    have hdesc : ∀ t, 0 ≤ t → F z lam (w (t + 1)) ≤
        F z lam (w t) - η / 2 * ‖gradF z lam (w t)‖ ^ 2 := by
      intro t _
      rw [hw]
      exact smooth_descent hn hd.norm_le hη (by nlinarith) (w t)
    obtain ⟨-, -, hconv⟩ := converges_of_descent hη hlam hρ1 w 0 hdesc
    exact hconv
  · -- `1 ≤ η < η♯_3`: Lemma 8 (d), then Lemma 6
    have hcond := small_eta_condition hn hγ hγ1 hη1 hbig hη3n h256 hlam1
    obtain ⟨t, -, ht⟩ := lemma8_moderate hd hη1 hlam.le hcond w hw
    obtain ⟨-, hK1, hK2, hK4⟩ := standing_gen hd hlam hlam0 hη hc0
    obtain ⟨-, -, -, hconv⟩ := lemma6_trajectory hd hη1 hlam hK1 hK2 hK4 w hw t ht
    exact hconv

/-- **Corollary 5 (three dimensions), convergence.** Let the data have rank at most three
(for example `d ≤ 3`) and `0 < λ ≤ λ₀`. Every stepsize `η♯_3 ≤ η ≤ c♯_3/(λ ln(1/λ))` gives
`w_t → w_λ` from every `w₀`. If moreover `λ ≤ λ₁ = γ⁴/(288 n (η♯_3)²)`, then this holds for
every `0 < η ≤ c♯_3/(λ ln(1/λ))`. -/
theorem corollary5 (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) :
    ∃ η3 c3 : ℝ, (n : ℝ) ≤ η3 ∧ 0 < c3 ∧ c3 ≤ c0 γ ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) ≤ 3 →
      ∀ lam η : ℝ, 0 < lam → lam ≤ lam0 γ n → 0 < η → η ≤ c3 / (lam * log (1 / lam)) →
      (η3 ≤ η ∨ lam ≤ γ ^ 4 / (288 * n * η3 ^ 2)) →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
      ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  obtain ⟨η3, c3, C3, hη3n, h256, hc3, hc30, hC3, H⟩ := cor5_large.{u} n γ hn hγ
  exact ⟨η3, c3, hη3n, hc3, hc30, conv_of_large hn hγ hη3n h256 hc30 H⟩

end LogReg
