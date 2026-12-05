/-
Section 7.4: the rate in Corollary 5.

With `η = c♯_3/(λΛ) ≥ η♯_3`, `F(w_t) - F* ≤ ε` for all
`t ≥ K Λ (Λ + ln(1/ε) + ln(2 + ‖w₀‖))`, with `K = 1 + 2C♯_3 + (6 ln(513/γ⁴) + ln(290/γ²) + 9)/c♯_3`.

* `entry_first`: the first entry time `τ₀ ≤ τ`, with `‖w_{τ₀}‖ ≤ ‖w₀‖ + 17η/γ` (Lemma 8 (b), (c)).
* `F_entry_le`: at `τ₀`, all margins are positive, so `L(w_{τ₀}) ≤ 1` and
  `F(w_{τ₀}) - F* ≤ 290 (1 + ‖w₀‖²)/(γ²λ)` (the paper has 580).
* `time_le`: the arithmetic for `T(ε)`.
-/
import LogReg.Corollary5

open Real Set Finset Module Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- `ℓ(m) ≤ 2 s(m)` for `m ≥ 0`. -/
lemma ell_le_two_sig {m : ℝ} (hm : 0 ≤ m) : ell m ≤ 2 * sig m := by
  unfold ell sig
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < 1 + exp (-m))
  have h2 : exp (-m) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have h3 : exp (-m) * (1 + exp m) = exp (-m) + 1 := by
    rw [mul_add, mul_one, ← exp_add, neg_add_cancel, exp_zero]
  have h4 : exp (-m) ≤ 2 * (1 + exp m)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  linarith

section entry

variable {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {η lam : ℝ}

include hd in
/-- The first entry time, with the bound `‖w_{τ₀}‖ ≤ ‖w₀‖ + 17η/γ`. -/
theorem entry_first (hη1 : 1 ≤ η) (hlam : 0 < lam) (hρ : η * lam ≤ 1 / 2)
    (hlog : 2 * log (η / theta0 γ η n) ≤ η) {w : ℕ → E}
    (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) {τ : ℕ} (hτ : P z η (w τ) ≤ theta0 γ η n) :
    ∃ τ0 ≤ τ, P z η (w τ0) ≤ theta0 γ η n ∧ ‖w τ0‖ ≤ ‖w 0‖ + 17 * η / γ := by
  classical
  have hγ := hd.gamma_pos
  have hη0 : 0 < η := by linarith
  have hex : ∃ t, P z η (w t) ≤ theta0 γ η n := ⟨τ, hτ⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hτ, Nat.find_spec hex, ?_⟩
  have hmin : ∀ s < Nat.find hex, theta0 γ η n < P z η (w s) := fun s hs =>
    not_le.1 (Nat.find_min hex hs)
  obtain ⟨-, ⟨T0, -, hor, -, hZ0⟩, hc⟩ := lemma8_large hd hη1 hlam hρ hlog w hw
  set c := 2 * η / γ with hc_def
  have hc0 : 0 ≤ c := by positivity
  rcases le_or_gt (Nat.find hex) T0 with h | h
  · -- before `T₀`: `‖w_{τ₀} - c e₁‖ ≤ ‖w₀ - c e₁‖`
    have h1 := hZ0 (Nat.find hex) h
    have h2 : ‖w (Nat.find hex) - c • e₁‖ ≤ ‖w 0 - c • e₁‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
    have h3 : ‖c • e₁‖ = c := by rw [norm_smul, hd.e₁_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hc0]
    have h4 : ‖w (Nat.find hex)‖ ≤ ‖w (Nat.find hex) - c • e₁‖ + ‖c • e₁‖ := by
      have := norm_add_le (w (Nat.find hex) - c • e₁) (c • e₁)
      rwa [sub_add_cancel] at this
    have h5 : ‖w 0 - c • e₁‖ ≤ ‖w 0‖ + ‖c • e₁‖ := norm_sub_le _ _
    have h6 : 2 * c ≤ 17 * η / γ := by
      have e : 2 * c = 4 * η / γ := by rw [hc_def]; ring
      rw [e]; exact div_le_div_of_nonneg_right (by linarith) hγ.le
    linarith
  · -- after `T₀`: Lemma 8 (c)
    have hZ : ‖w T0 - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2 := by
      rcases hor with h1 | h1
      · exact h1
      · exact absurd h1 (not_le.2 (hmin T0 h))
    have := (hc T0 (Nat.find hex) hZ h.le fun s _ hs => hmin s hs).2
    linarith [norm_nonneg (w 0)]

include hd in
/-- At an entry time with `‖w_τ‖ ≤ ‖w₀‖ + 17η/γ`:
`F(w_τ) - F* ≤ 290 (1 + ‖w₀‖²)/(γ²λ)`. -/
theorem F_entry_le (hnη : (n : ℝ) ≤ η) (hlam : 0 < lam) (hρ : η * lam ≤ 1) (hlam1 : lam ≤ 1)
    {x : E} (hP : P z η x ≤ theta0 γ η n) {W : ℝ} (hx : ‖x‖ ≤ W + 17 * η / γ) :
    F z lam x - Fstar z lam ≤ 290 * (1 + W ^ 2) / (γ ^ 2 * lam) := by
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hn' : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hη : 0 < η := lt_of_lt_of_le hn' hnη
  have hθ : theta0 γ η n ≤ 1 / 16 := by
    unfold theta0
    have : γ ^ 2 ≤ 1 := by nlinarith
    have := min_le_left 1 (η / n)
    have : γ ^ 2 / 16 * min 1 (η / n) ≤ γ ^ 2 / 16 * 1 :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  -- every margin is positive, so `L(x) ≤ 2P/η ≤ 1`
  have hsig : ∀ i, sig ⟪z i, x⟫ ≤ 1 / 16 := by
    intro i
    have h1 := sig_le_nP (z := z) hd.n_pos hη x i
    have h2 : n * P z η x / η ≤ P z η x := by
      rw [div_le_iff₀ hη]
      have := P_pos (z := z) hd.n_pos hη x
      nlinarith
    linarith
  have hL : (1 / n : ℝ) * ∑ i, ell ⟪z i, x⟫ ≤ 1 := by
    have h1 : ∑ i, ell ⟪z i, x⟫ ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm : 0 < ⟪z i, x⟫ := pos_of_sig_lt_half (by linarith [hsig i])
      have := ell_le_two_sig hm.le
      linarith [hsig i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    calc (1 / n : ℝ) * ∑ i, ell ⟪z i, x⟫ ≤ 1 / n * n := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by field_simp
  have hF0 : 0 ≤ Fstar z lam := Real.iInf_nonneg fun y => F_nonneg hlam.le y
  -- `F(x) ≤ 1 + λ(W² + 289η²/γ²) ≤ 290(1 + W²)/(γ²λ)`
  have hx2 : ‖x‖ ^ 2 ≤ 2 * W ^ 2 + 2 * (17 * η / γ) ^ 2 := by
    have h0 : 0 ≤ ‖x‖ := norm_nonneg _
    have := pow_le_pow_left₀ h0 hx 2
    nlinarith [sq_nonneg (W - 17 * η / γ)]
  have hF : F z lam x ≤ 1 + lam * (W ^ 2 + 289 * η ^ 2 / γ ^ 2) := by
    unfold F
    have := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ lam / 2)
    have e : lam / 2 * (2 * W ^ 2 + 2 * (17 * η / γ) ^ 2) = lam * (W ^ 2 + 289 * η ^ 2 / γ ^ 2) := by
      ring
    linarith
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hD : 1 + lam * (W ^ 2 + 289 * η ^ 2 / γ ^ 2) ≤ 290 * (1 + W ^ 2) / (γ ^ 2 * lam) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : γ ^ 2 * lam ≤ 1 := by nlinarith
    have h2 : lam * W ^ 2 * (γ ^ 2 * lam) ≤ W ^ 2 := by
      have : lam * (γ ^ 2 * lam) ≤ 1 := by nlinarith
      nlinarith [sq_nonneg W]
    have h3 : lam * (289 * η ^ 2 / γ ^ 2) * (γ ^ 2 * lam) ≤ 289 := by
      have e : lam * (289 * η ^ 2 / γ ^ 2) * (γ ^ 2 * lam) = 289 * (η * lam) ^ 2 := by
        field_simp
      rw [e]
      have : (η * lam) ^ 2 ≤ 1 := by
        have := mul_pos hη hlam
        nlinarith
      linarith
    nlinarith [sq_nonneg W]
  linarith

end entry

/-- The time constant `K` of Corollary 5. -/
noncomputable def Krate (γ c3 C3 : ℝ) : ℝ :=
  1 + 2 * C3 + (6 * log (513 / γ ^ 4) + log (290 / γ ^ 2) + 10) / c3

/-- `t₁ ≤ 1 + (6/c)(ln(513/γ⁴) Λ) + (6/c)(Λ ln(2 + W))` when `ρ = c/Λ ≤ 1`, `η ≥ 1`. -/
lemma t1_le {γ η lam c3 W : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : 1 ≤ η) (hlam : 0 < lam)
    (hc3 : 0 < c3) (hρ : η * lam * log (1 / lam) = c3) (hρ1 : η * lam ≤ 1) (hW : 0 ≤ W) :
    entryT1 γ η (η * lam) W ≤ 1 + 6 / c3 * (log (513 / γ ^ 4) * log (1 / lam)) +
      6 / c3 * (log (1 / lam) * log (2 + W)) := by
  have hρ0 : 0 < η * lam := mul_pos (by linarith) hlam
  have hγ4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hX : 2 + 512 * (η * lam) * W / γ ^ 4 + γ * W / (12 * η) ≤ 513 / γ ^ 4 * (2 + W) := by
    have h1 : 512 * (η * lam) * W / γ ^ 4 ≤ 512 * W / γ ^ 4 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : γ * W / (12 * η) ≤ W / γ ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : γ * γ ^ 4 ≤ 1 := by nlinarith
      nlinarith
    have h3 : 2 ≤ 2 * (513 / γ ^ 4) := by
      have : 1 ≤ 513 / γ ^ 4 := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have e : 513 / γ ^ 4 * (2 + W) = 2 * (513 / γ ^ 4) + 512 * W / γ ^ 4 + W / γ ^ 4 := by ring
    linarith
  have hlogX : log (2 + 512 * (η * lam) * W / γ ^ 4 + γ * W / (12 * η)) ≤
      log (513 / γ ^ 4) + log (2 + W) := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) hX
  have hΛ0 : 0 < log (1 / lam) := by
    have : 0 < η * lam * log (1 / lam) := hρ ▸ hc3
    exact pos_of_mul_pos_right this hρ0.le
  have hΛne := hΛ0.ne'
  have hρne := hρ0.ne'
  have h6 : 6 / (η * lam) = 6 / c3 * log (1 / lam) := by rw [← hρ]; field_simp
  unfold entryT1
  rw [h6]
  have := mul_le_mul_of_nonneg_left hlogX (by positivity : (0 : ℝ) ≤ 6 / c3 * log (1 / lam))
  have e : 6 / c3 * log (1 / lam) * (log (513 / γ ^ 4) + log (2 + W)) =
      6 / c3 * (log (513 / γ ^ 4) * log (1 / lam)) + 6 / c3 * (log (1 / lam) * log (2 + W)) := by
    ring
  linarith

/-- `(1/ρ) ln(290(1 + W²)/(γ²λε)) = (1/c) Λ (ln(290/γ²) + ln(1 + W²) + Λ + ln(1/ε))`. -/
lemma logD_eq {γ η lam c3 W ε : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hε : 0 < ε)
    (hρ0 : 0 < η * lam) (hc3 : 0 < c3) (hρ : η * lam * log (1 / lam) = c3) :
    1 / (η * lam) * log (290 * (1 + W ^ 2) / (γ ^ 2 * lam) / ε) =
      1 / c3 * log (1 / lam) * (log (290 / γ ^ 2) + log (1 + W ^ 2) + log (1 / lam) +
        log (1 / ε)) := by
  have hΛne : log (1 / lam) ≠ 0 := by
    have : 0 < η * lam * log (1 / lam) := hρ ▸ hc3
    exact (pos_of_mul_pos_right this hρ0.le).ne'
  have hρne := hρ0.ne'
  have h1 : 1 / (η * lam) = 1 / c3 * log (1 / lam) := by
    rw [← hρ]; field_simp
  have e : 290 * (1 + W ^ 2) / (γ ^ 2 * lam) / ε = (290 / γ ^ 2) * (1 + W ^ 2) * (1 / lam) *
      (1 / ε) := by field_simp
  rw [h1, e, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]

/-- The arithmetic for `T(ε)`: with `ρ = c/Λ`, `η ≥ 1`, `ρ ≤ 1`,
`t₁ + C Λ (1 + ln B) + (1/ρ) ln(290 (1 + W²)/(γ² λ ε)) ≤ K Λ (Λ + ln(1/ε) + ln(2 + W))`. -/
lemma time_le {γ η lam c3 C3 W ε : ℝ} {n : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : 1 ≤ η)
    (hn1 : (1 : ℝ) ≤ n) (hlam : 0 < lam) (hΛ1 : 1 ≤ log (1 / lam))
    (hηl : η ≤ 1 / lam) (hc3 : 0 < c3) (hC3 : 0 ≤ C3) (hρ : η * lam * log (1 / lam) = c3)
    (hρ1 : η * lam ≤ 1) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    entryT1 γ η (η * lam) W + C3 * log (1 / lam) * (1 + log (η / n)) +
        1 / (η * lam) * log (290 * (1 + W ^ 2) / (γ ^ 2 * lam) / ε) ≤
      Krate γ c3 C3 * log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + W)) := by
  have hρ0 : 0 < η * lam := mul_pos (by linarith) hlam
  have A1 := t1_le hγ hγ1 hη1 hlam hc3 hρ hρ1 hW (W := W)
  have hD := logD_eq hγ hlam hε hρ0 hc3 hρ (W := W)
  rw [hD]
  set Λ := log (1 / lam) with hΛ
  set Lε := log (1 / ε) with hLε
  set ℓw := log (2 + W) with hℓw
  set l513 := log (513 / γ ^ 4) with hl513d
  set l290 := log (290 / γ ^ 2) with hl290d
  set S := Λ * (Λ + Lε + ℓw) with hS
  have hLε0 : 0 ≤ Lε := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hℓw0 : 0 ≤ ℓw := log_nonneg (by linarith)
  have hγ4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hl513 : 0 ≤ l513 := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hl290 : 0 ≤ l290 := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hΛS : Λ ≤ S := by
    have : 1 ≤ Λ + Lε + ℓw := by linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have hS1 : 1 ≤ S := hΛ1.trans hΛS
  have hΛΛ : Λ * Λ ≤ S := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hΛL : Λ * Lε ≤ S := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hΛw : Λ * ℓw ≤ S := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hc6 : (0 : ℝ) ≤ 6 / c3 := by positivity
  have hc1 : (0 : ℝ) ≤ 1 / c3 := by positivity
  -- (A1)
  have j1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛS hl513) hc6
  have j2 := mul_le_mul_of_nonneg_left hΛw hc6
  have B1 : entryT1 γ η (η * lam) W ≤ S + 6 / c3 * (l513 * S) + 6 / c3 * S := by linarith
  -- (A2)
  have hB : 1 + log (η / n) ≤ 2 * Λ := by
    have : log (η / n) ≤ Λ := by
      apply log_le_log (by have : (0 : ℝ) < n := by linarith
                           positivity)
      exact (div_le_self (by linarith) hn1).trans hηl
    linarith
  have B2 : C3 * Λ * (1 + log (η / n)) ≤ 2 * C3 * S := by
    have h1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ C3 * Λ)
    have h2 := mul_le_mul_of_nonneg_left hΛΛ (by positivity : (0 : ℝ) ≤ 2 * C3)
    have e : C3 * Λ * (2 * Λ) = 2 * C3 * (Λ * Λ) := by ring
    linarith
  -- (A3)
  have hW2 : log (1 + W ^ 2) ≤ 2 * ℓw := by
    have e : log ((2 + W) ^ 2) = 2 * ℓw := by rw [log_pow, hℓw]; push_cast; ring
    rw [← e]
    exact log_le_log (by positivity) (by nlinarith)
  have hw2 : Λ * log (1 + W ^ 2) ≤ 2 * S := by
    have := mul_le_mul_of_nonneg_left hW2 (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛS hl290) hc1
  have k2 := mul_le_mul_of_nonneg_left hw2 hc1
  have k3 := mul_le_mul_of_nonneg_left hΛΛ hc1
  have k4 := mul_le_mul_of_nonneg_left hΛL hc1
  have e : 1 / c3 * Λ * (l290 + log (1 + W ^ 2) + Λ + Lε) = 1 / c3 * (l290 * Λ) +
      1 / c3 * (Λ * log (1 + W ^ 2)) + 1 / c3 * (Λ * Λ) + 1 / c3 * (Λ * Lε) := by ring
  have e2 : 1 / c3 * (2 * S) = 2 / c3 * S := by ring
  have hK : Krate γ c3 C3 * Λ * (Λ + Lε + ℓw) =
      (S + 6 / c3 * (l513 * S) + 6 / c3 * S) + 2 * C3 * S +
        (1 / c3 * (l290 * S) + 2 / c3 * S + 1 / c3 * S + 1 / c3 * S) := by
    rw [hS]; unfold Krate; rw [← hl513d, ← hl290d]; field_simp; ring
  linarith

universe u

/-- The rate of Corollary 5, for given constants with the conclusion of `cor5_large`. -/
theorem rate_of_large {n : ℕ} {γ : ℝ} (hn : 0 < n) (hγ : 0 < γ) {η3 c3 C3 : ℝ}
    (hη3n : (n : ℝ) ≤ η3) (h256 : 256 / γ ^ 2 ≤ η3) (hc3 : 0 < c3) (hc30 : c3 ≤ c0 γ)
    (hC3 : 0 ≤ C3) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {z : Fin n → E} {e₁ : E} (hd : Separable z γ e₁)
    {lam : ℝ} (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n)
    (hη3 : η3 ≤ c3 / (lam * log (1 / lam)))
    {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z (c3 / (lam * log (1 / lam))) lam (w t))
    (hτ : ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ (c3 / (lam * log (1 / lam)))
        (c3 / (lam * log (1 / lam)) * lam) ‖w 0‖ +
        C3 * log (1 / lam) * (1 + log (c3 / (lam * log (1 / lam)) / n)) ∧
      P z (c3 / (lam * log (1 / lam))) (w τ) ≤ theta0 γ (c3 / (lam * log (1 / lam))) n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℕ}
    (ht : Krate γ c3 C3 * log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t) :
    F z lam (w t) - Fstar z lam ≤ ε := by
  set η := c3 / (lam * log (1 / lam)) with hηdef
  have hγ1 := hd.gamma_le_one
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam32 : lam ≤ γ ^ 2 / 32 :=
    (hlam0.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have hΛ1 : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : lam ≤ 1 / 32 := hlam32.trans (by nlinarith)
    have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    linarith [exp_one_lt_d9]
  have hlam1 : lam ≤ 1 := hlam32.trans (by nlinarith)
  have hη_n : (n : ℝ) ≤ η := hη3n.trans hη3
  have hη1 : 1 ≤ η := hn1.trans hη_n
  have hη0 : 0 < η := by linarith
  have hρc : η * lam * log (1 / lam) = c3 := by
    rw [hηdef]; field_simp
  have hc01 : c3 ≤ 1 / 256 := by
    refine hc30.trans ?_
    unfold c0
    have : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
    linarith
  have hρ : η * lam ≤ c3 := by
    have := mul_le_mul_of_nonneg_left hΛ1 (mul_pos hη0 hlam).le
    linarith
  have hρ1 : η * lam ≤ 1 := by linarith
  have hρ2 : η * lam ≤ 1 / 2 := by linarith
  have hηl : η ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
  have hθ : theta0 γ η n = γ ^ 2 / 16 := by
    rw [theta0, min_eq_left (by rw [le_div_iff₀ hn']; linarith), mul_one]
  have hlog : 2 * log (η / theta0 γ η n) ≤ η := by
    rw [hθ]; exact two_log_le hγ (h256.trans hη3)
  -- the first entry time, and the gap at entry
  obtain ⟨τ, hτb, hτP⟩ := hτ
  obtain ⟨τ0, hτ0, hP0, hnorm0⟩ := entry_first hd hη1 hlam hρ2 hlog hw hτP
  have hW0 := norm_nonneg (w 0)
  have hgap := F_entry_le hd hη_n hlam hρ1 hlam1 hP0 hnorm0
  -- geometric decay after `τ₀` (Lemma 6)
  have hc0 : η * lam * log (1 / lam) ≤ c0 γ := by rw [hρc]; exact hc30
  obtain ⟨-, hK1, hK2, hK4⟩ := standing_gen hd hlam hlam0 hη0 hc0
  obtain ⟨-, -, hrate, -⟩ := lemma6_trajectory hd hη1 hlam hK1 hK2 hK4 w hw τ0 hP0
  have hdecay : ∀ k : ℕ, F z lam (w (τ0 + k)) - Fstar z lam ≤
      (1 - η * lam) ^ k * (F z lam (w τ0) - Fstar z lam) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hrate (τ0 + k) (by omega)
      have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 - η * lam)
      rw [show τ0 + (k + 1) = τ0 + k + 1 by ring, pow_succ']
      linarith [show (1 - η * lam) * ((1 - η * lam) ^ k * (F z lam (w τ0) - Fstar z lam)) =
        (1 - η * lam) * (1 - η * lam) ^ k * (F z lam (w τ0) - Fstar z lam) by ring]
  -- the time bound
  have htime := time_le (n := n) hγ hγ1 hη1 hn1 hlam hΛ1 hηl hc3 hC3 hρc hρ1 hW0 hε hε1
  have hτ0b : (τ0 : ℝ) ≤ τ := by exact_mod_cast hτ0
  set D0 := 290 * (1 + ‖w 0‖ ^ 2) / (γ ^ 2 * lam) with hD0
  have hD0pos : 0 < D0 := by positivity
  have hlogD : 0 ≤ 1 / (η * lam) * log (D0 / ε) := by
    apply mul_nonneg (by have := mul_pos hη0 hlam; positivity)
    apply log_nonneg
    rw [le_div_iff₀ hε]
    have : 1 ≤ D0 := by
      rw [hD0, le_div_iff₀ (by positivity)]
      have : γ ^ 2 * lam ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖w 0‖]
    linarith
  have hτ0t : τ0 ≤ t := by
    have : (τ0 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have hk : 1 / (η * lam) * log (D0 / ε) ≤ ((t - τ0 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hτ0t]
    linarith
  have hρk : log (D0 / ε) ≤ η * lam * ((t - τ0 : ℕ) : ℝ) := by
    have hρ0 : 0 < η * lam := mul_pos hη0 hlam
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hρ0] at hk
    linarith
  have hdk := hdecay (t - τ0)
  rw [show τ0 + (t - τ0) = t by omega] at hdk
  have hpow := one_sub_pow_le_exp (ρ := η * lam) hρ1 (t - τ0)
  have hexp : exp (-(η * lam * ((t - τ0 : ℕ) : ℝ))) ≤ ε / D0 := by
    calc exp (-(η * lam * ((t - τ0 : ℕ) : ℝ))) ≤ exp (-log (D0 / ε)) := exp_le_exp.2 (by linarith)
      _ = ε / D0 := by rw [exp_neg, exp_log (by positivity), inv_div]
  have hgap0 : 0 ≤ F z lam (w τ0) - Fstar z lam := by
    have := Fstar_le (z := z) hlam.le (w τ0); linarith
  calc F z lam (w t) - Fstar z lam ≤ (1 - η * lam) ^ (t - τ0) * (F z lam (w τ0) - Fstar z lam) := hdk
    _ ≤ exp (-(η * lam * ((t - τ0 : ℕ) : ℝ))) * D0 :=
        mul_le_mul hpow hgap hgap0 (by positivity)
    _ ≤ ε / D0 * D0 := mul_le_mul_of_nonneg_right hexp hD0pos.le
    _ = ε := by field_simp

/-- The conclusions of Corollary 5, for given constants with the conclusion of `cor5_large`,
with `K = max{0, Krate}`. -/
theorem cor5_of_large {n : ℕ} {γ : ℝ} (hn : 0 < n) (hγ : 0 < γ) {η3 c3 C3 : ℝ}
    (hη3n : (n : ℝ) ≤ η3) (h256 : 256 / γ ^ 2 ≤ η3) (hc3 : 0 < c3) (hc30 : c3 ≤ c0 γ)
    (hC3 : 0 ≤ C3)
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
      ∀ lam : ℝ, 0 < lam → lam ≤ lam0 γ n →
      (∀ η : ℝ, 0 < η → η ≤ c3 / (lam * log (1 / lam)) →
        (η3 ≤ η ∨ lam ≤ γ ^ 4 / (288 * n * η3 ^ 2)) →
        ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z η lam (w t)) →
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar)) ∧
      (η3 ≤ c3 / (lam * log (1 / lam)) →
        ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z (c3 / (lam * log (1 / lam))) lam (w t)) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ,
          max 0 (Krate γ c3 C3) * log (1 / lam) *
            (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t →
          F z lam (w t) - Fstar z lam ≤ ε) := by
  intro E _ _ _ z e₁ hd hr3 lam hlam hlam0
  refine ⟨fun η hη hηc hcase w hw =>
    conv_of_large hn hγ hη3n h256 hc30 H E z e₁ hd hr3 lam η hlam hlam0 hη hηc hcase w hw, ?_⟩
  intro hη3 w hw ε hε hε1 t ht
  have hγ1 := hd.gamma_le_one
  have hlam32 : lam ≤ γ ^ 2 / 32 :=
    (hlam0.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            linarith))
  have hΛ1 : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : lam ≤ 1 / 32 := hlam32.trans (by nlinarith)
    have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    linarith [exp_one_lt_d9]
  have hS : 0 ≤ log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) := by
    have : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have : 0 ≤ log (2 + ‖w 0‖) := log_nonneg (by linarith [norm_nonneg (w 0)])
    positivity
  have ht' : Krate γ c3 C3 * log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t := by
    have := mul_le_mul_of_nonneg_right (le_max_right 0 (Krate γ c3 C3)) hS
    linarith [show max 0 (Krate γ c3 C3) * log (1 / lam) *
      (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) = max 0 (Krate γ c3 C3) *
      (log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖))) by ring,
      show Krate γ c3 C3 * log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) =
      Krate γ c3 C3 * (log (1 / lam) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖))) by ring]
  have hηpos : 0 < c3 / (lam * log (1 / lam)) := by positivity
  obtain ⟨τ, hτ, hP, -, -⟩ := H E z e₁ hd hr3 lam _ hlam hlam0 hη3
    (le_of_eq (by field_simp)) w hw
  exact rate_of_large hn hγ hη3n h256 hc3 hc30 hC3 hd hlam hlam0 hη3 hw ⟨τ, hτ, hP⟩ hε hε1 ht'

/-- **Corollary 5 (three dimensions).** Let the data have rank at most three (for example
`d ≤ 3`) and `0 < λ ≤ λ₀`. There are `η♯_3 ≥ n`, `c♯_3 ∈ (0, c₀]` and `K ≥ 0`, depending only
on `(n, γ)`, such that:
* every stepsize `η♯_3 ≤ η ≤ c♯_3/(λ ln(1/λ))` gives `w_t → w_λ` from every `w₀`, and if
  `λ ≤ λ₁ = γ⁴/(288 n (η♯_3)²)`, so does every `0 < η ≤ c♯_3/(λ ln(1/λ))`;
* with `η = c♯_3/(λ ln(1/λ)) ≥ η♯_3`, for every `w₀` and `ε ∈ (0, 1]`, `F(w_t) - F* ≤ ε`
  for all `t ≥ T(ε) = K Λ (Λ + ln(1/ε) + ln(2 + ‖w₀‖))`. -/
theorem corollary5_full (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) :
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
          F z lam (w t) - Fstar z lam ≤ ε) := by
  obtain ⟨η3, c3, C3, hη3n, h256, hc3, hc30, hC3, H⟩ := cor5_large.{u} n γ hn hγ
  exact ⟨η3, c3, max 0 (Krate γ c3 C3), hη3n, hc3, hc30, le_max_left _ _,
    cor5_of_large hn hγ hη3n h256 hc3 hc30 hC3 H⟩

/-- **Corollary 5 for `d = 3`** (the open question of Wu–Marion–Bartlett for `d = 3`).
For data in `ℝ³` the rank is at most three, so the conclusions of `corollary5_full` hold with
no assumption on the rank. -/
theorem corollary5_dim3 (n : ℕ) (γ : ℝ) (hn : 0 < n) (hγ : 0 < γ) :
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
          F z lam (w t) - Fstar z lam ≤ ε) := by
  obtain ⟨η3, c3, K, h1, h2, h3, h4, H⟩ := corollary5_full.{0} n γ hn hγ
  refine ⟨η3, c3, K, h1, h2, h3, h4, fun z e₁ hd => H _ z e₁ hd ?_⟩
  exact (Submodule.finrank_le _).trans (by simp)

end LogReg
