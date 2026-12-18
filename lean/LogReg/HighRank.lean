/-
Remark (higher rank): the rate of Corollary 5 for data of any rank `r ≥ 3`.

With `k = r - 2` and `η = c♯_r/(λ Λ^k) ≥ η♯_r`, for every `w₀` and `ε ∈ (0, 1]`,
`F(w_t) - F* ≤ ε` for all `t ≥ K Λ^k (Λ + ln(1/ε) + ln(2 + ‖w₀‖))`, with
`K = 1 + 2^k C♯_r + (6 ln(513/γ⁴) + ln(290/γ²) + 10)/c♯_r`.

The proof is the proof of the rate in Corollary 5 (`rate_of_large`), with `ρ = c/Λ^k` in place
of `ρ = c/Λ`, and Theorem 4 in place of `cor5_large`.
-/
import LogReg.Cor5Rate

open Real Set Finset Module Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

/-- The time constant `K` of the higher-rank remark. -/
noncomputable def KrateR (γ c C : ℝ) (k : ℕ) : ℝ :=
  1 + 2 ^ k * C + (6 * log (513 / γ ^ 4) + log (290 / γ ^ 2) + 10) / c

/-- `t₁ ≤ 1 + (6/c)(ln(513/γ⁴) Λ^k) + (6/c)(Λ^k ln(2 + W))` when `ρ = c/Λ^k ≤ 1`, `η ≥ 1`. -/
lemma t1_le_k {γ η lam c W : ℝ} {k : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : 1 ≤ η)
    (hlam : 0 < lam) (hc : 0 < c) (hρ : η * lam * log (1 / lam) ^ k = c) (hρ1 : η * lam ≤ 1)
    (hW : 0 ≤ W) :
    entryT1 γ η (η * lam) W ≤ 1 + 6 / c * (log (513 / γ ^ 4) * log (1 / lam) ^ k) +
      6 / c * (log (1 / lam) ^ k * log (2 + W)) := by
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
  have hΛk0 : 0 < log (1 / lam) ^ k := by
    have : 0 < η * lam * log (1 / lam) ^ k := hρ ▸ hc
    exact pos_of_mul_pos_right this hρ0.le
  have hΛne := hΛk0.ne'
  have hρne := hρ0.ne'
  have h6 : 6 / (η * lam) = 6 / c * log (1 / lam) ^ k := by rw [← hρ]; field_simp
  unfold entryT1
  rw [h6]
  have := mul_le_mul_of_nonneg_left hlogX (by positivity : (0 : ℝ) ≤ 6 / c * log (1 / lam) ^ k)
  have e : 6 / c * log (1 / lam) ^ k * (log (513 / γ ^ 4) + log (2 + W)) =
      6 / c * (log (513 / γ ^ 4) * log (1 / lam) ^ k) +
        6 / c * (log (1 / lam) ^ k * log (2 + W)) := by
    ring
  linarith

/-- `(1/ρ) ln(290(1 + W²)/(γ²λε)) = (1/c) Λ^k (ln(290/γ²) + ln(1 + W²) + Λ + ln(1/ε))`. -/
lemma logD_eq_k {γ η lam c W ε : ℝ} {k : ℕ} (hγ : 0 < γ) (hlam : 0 < lam) (hε : 0 < ε)
    (hρ0 : 0 < η * lam) (hc : 0 < c) (hρ : η * lam * log (1 / lam) ^ k = c) :
    1 / (η * lam) * log (290 * (1 + W ^ 2) / (γ ^ 2 * lam) / ε) =
      1 / c * log (1 / lam) ^ k * (log (290 / γ ^ 2) + log (1 + W ^ 2) + log (1 / lam) +
        log (1 / ε)) := by
  have hΛne : log (1 / lam) ^ k ≠ 0 := by
    have : 0 < η * lam * log (1 / lam) ^ k := hρ ▸ hc
    exact (pos_of_mul_pos_right this hρ0.le).ne'
  have hρne := hρ0.ne'
  have h1 : 1 / (η * lam) = 1 / c * log (1 / lam) ^ k := by
    rw [← hρ]; field_simp
  have e : 290 * (1 + W ^ 2) / (γ ^ 2 * lam) / ε = (290 / γ ^ 2) * (1 + W ^ 2) * (1 / lam) *
      (1 / ε) := by field_simp
  rw [h1, e, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]

/-- The arithmetic for `T(ε)`: with `ρ = c/Λ^k`, `η ≥ n ≥ 1`, `ρ ≤ 1`,
`t₁ + C Λ (1 + ln B)^k + (1/ρ) ln(290 (1 + W²)/(γ² λ ε)) ≤ K Λ^k (Λ + ln(1/ε) + ln(2 + W))`. -/
lemma time_le_k {γ η lam c C W ε : ℝ} {n k : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : 1 ≤ η)
    (hn1 : (1 : ℝ) ≤ n) (hηn : (n : ℝ) ≤ η) (hlam : 0 < lam) (hΛ1 : 1 ≤ log (1 / lam))
    (hηl : η ≤ 1 / lam) (hc : 0 < c) (hC : 0 ≤ C) (hρ : η * lam * log (1 / lam) ^ k = c)
    (hρ1 : η * lam ≤ 1) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    entryT1 γ η (η * lam) W + C * log (1 / lam) * (1 + log (η / n)) ^ k +
        1 / (η * lam) * log (290 * (1 + W ^ 2) / (γ ^ 2 * lam) / ε) ≤
      KrateR γ c C k * log (1 / lam) ^ k * (log (1 / lam) + log (1 / ε) + log (2 + W)) := by
  have hρ0 : 0 < η * lam := mul_pos (by linarith) hlam
  have A1 := t1_le_k hγ hγ1 hη1 hlam hc hρ hρ1 hW (W := W)
  have hD := logD_eq_k hγ hlam hε hρ0 hc hρ (W := W)
  rw [hD]
  set Λ := log (1 / lam) with hΛ
  set Lε := log (1 / ε) with hLε
  set ℓw := log (2 + W) with hℓw
  set l513 := log (513 / γ ^ 4) with hl513d
  set l290 := log (290 / γ ^ 2) with hl290d
  set Λk := Λ ^ k with hΛk
  set S := Λk * (Λ + Lε + ℓw) with hS
  have hLε0 : 0 ≤ Lε := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hℓw0 : 0 ≤ ℓw := log_nonneg (by linarith)
  have hγ4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hl513 : 0 ≤ l513 := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hl290 : 0 ≤ l290 := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hΛk1 : 1 ≤ Λk := one_le_pow₀ hΛ1
  have hsum1 : 1 ≤ Λ + Lε + ℓw := by linarith
  have hΛkS : Λk ≤ S := by
    have := mul_le_mul_of_nonneg_left hsum1 (by linarith : (0 : ℝ) ≤ Λk)
    linarith
  have hS1 : 1 ≤ S := hΛk1.trans hΛkS
  have hΛΛ : Λk * Λ ≤ S := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hΛL : Λk * Lε ≤ S := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hΛw : Λk * ℓw ≤ S := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hc6 : (0 : ℝ) ≤ 6 / c := by positivity
  have hc1 : (0 : ℝ) ≤ 1 / c := by positivity
  -- (A1)
  have j1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛkS hl513) hc6
  have j2 := mul_le_mul_of_nonneg_left hΛw hc6
  have B1 : entryT1 γ η (η * lam) W ≤ S + 6 / c * (l513 * S) + 6 / c * S := by linarith
  -- (A2)
  have hB0 : 0 ≤ log (η / n) := log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : 1 + log (η / n) ≤ 2 * Λ := by
    have : log (η / n) ≤ Λ := by
      apply log_le_log (by have : (0 : ℝ) < n := by linarith
                           positivity)
      exact (div_le_self (by linarith) hn1).trans hηl
    linarith
  have hBk : (1 + log (η / n)) ^ k ≤ (2 * Λ) ^ k := pow_le_pow_left₀ (by linarith) hB k
  have B2 : C * Λ * (1 + log (η / n)) ^ k ≤ 2 ^ k * C * S := by
    have h1 := mul_le_mul_of_nonneg_left hBk (by positivity : (0 : ℝ) ≤ C * Λ)
    have h2 := mul_le_mul_of_nonneg_left hΛΛ (by positivity : (0 : ℝ) ≤ 2 ^ k * C)
    have e : C * Λ * (2 * Λ) ^ k = 2 ^ k * C * (Λk * Λ) := by rw [hΛk, mul_pow]; ring
    linarith
  -- (A3)
  have hW2 : log (1 + W ^ 2) ≤ 2 * ℓw := by
    have e : log ((2 + W) ^ 2) = 2 * ℓw := by rw [log_pow, hℓw]; push_cast; ring
    rw [← e]
    exact log_le_log (by positivity) (by nlinarith)
  have hw2 : Λk * log (1 + W ^ 2) ≤ 2 * S := by
    have := mul_le_mul_of_nonneg_left hW2 (by linarith : (0 : ℝ) ≤ Λk)
    linarith
  have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛkS hl290) hc1
  have k2 := mul_le_mul_of_nonneg_left hw2 hc1
  have k3 := mul_le_mul_of_nonneg_left hΛΛ hc1
  have k4 := mul_le_mul_of_nonneg_left hΛL hc1
  have e : 1 / c * Λk * (l290 + log (1 + W ^ 2) + Λ + Lε) = 1 / c * (l290 * Λk) +
      1 / c * (Λk * log (1 + W ^ 2)) + 1 / c * (Λk * Λ) + 1 / c * (Λk * Lε) := by ring
  have e2 : 1 / c * (2 * S) = 2 / c * S := by ring
  have hK : KrateR γ c C k * Λk * (Λ + Lε + ℓw) =
      (S + 6 / c * (l513 * S) + 6 / c * S) + 2 ^ k * C * S +
        (1 / c * (l290 * S) + 2 / c * S + 1 / c * S + 1 / c * S) := by
    rw [hS]; unfold KrateR; rw [← hl513d, ← hl290d]; field_simp; ring
  linarith

universe u

/-- Linear decay after an entry time: if `P(w_{τ₀}) ≤ θ₀`, `F(w_{τ₀}) - F* ≤ D` and
`t - τ₀ ≥ (1/ρ) ln(D/ε)`, then `F(w_t) - F* ≤ ε` (Lemma 6). -/
theorem decay_after_entry {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁)
    {η lam : ℝ} (hη1 : 1 ≤ η) (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n)
    (hc0 : η * lam * log (1 / lam) ≤ c0 γ) (hρ1 : η * lam ≤ 1)
    {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) {τ0 : ℕ}
    (hP0 : P z η (w τ0) ≤ theta0 γ η n) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    (hgap : F z lam (w τ0) - Fstar z lam ≤ D) {t : ℕ}
    (ht : (τ0 : ℝ) + 1 / (η * lam) * log (D / ε) ≤ t) (hlogD : 0 ≤ log (D / ε)) :
    F z lam (w t) - Fstar z lam ≤ ε := by
  have hη0 : 0 < η := by linarith
  have hρ0 : 0 < η * lam := mul_pos hη0 hlam
  obtain ⟨-, hK1, hK2, hK4⟩ := standing_gen hd hlam hlam0 hη0 hc0
  obtain ⟨-, -, hrate, -⟩ := lemma6_trajectory hd hη1 hlam hK1 hK2 hK4 w hw τ0 hP0
  have hdecay : ∀ j : ℕ, F z lam (w (τ0 + j)) - Fstar z lam ≤
      (1 - η * lam) ^ j * (F z lam (w τ0) - Fstar z lam) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hrate (τ0 + j) (by omega)
      have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 - η * lam)
      rw [show τ0 + (j + 1) = τ0 + j + 1 by ring, pow_succ']
      linarith [show (1 - η * lam) * ((1 - η * lam) ^ j * (F z lam (w τ0) - Fstar z lam)) =
        (1 - η * lam) * (1 - η * lam) ^ j * (F z lam (w τ0) - Fstar z lam) by ring]
  have hnn : 0 ≤ 1 / (η * lam) * log (D / ε) := mul_nonneg (by positivity) hlogD
  have hτ0t : τ0 ≤ t := by
    have : (τ0 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have hj : 1 / (η * lam) * log (D / ε) ≤ ((t - τ0 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hτ0t]
    linarith
  have hρj : log (D / ε) ≤ η * lam * ((t - τ0 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hρ0] at hj
    linarith
  have hdj := hdecay (t - τ0)
  rw [show τ0 + (t - τ0) = t by omega] at hdj
  have hpow := one_sub_pow_le_exp (ρ := η * lam) hρ1 (t - τ0)
  have hexp : exp (-(η * lam * ((t - τ0 : ℕ) : ℝ))) ≤ ε / D := by
    calc exp (-(η * lam * ((t - τ0 : ℕ) : ℝ))) ≤ exp (-log (D / ε)) := exp_le_exp.2 (by linarith)
      _ = ε / D := by rw [exp_neg, exp_log (by positivity), inv_div]
  have hgap0 : 0 ≤ F z lam (w τ0) - Fstar z lam := by
    have := Fstar_le (z := z) hlam.le (w τ0); linarith
  calc F z lam (w t) - Fstar z lam ≤ (1 - η * lam) ^ (t - τ0) * (F z lam (w τ0) - Fstar z lam) := hdj
    _ ≤ exp (-(η * lam * ((t - τ0 : ℕ) : ℝ))) * D :=
        mul_le_mul hpow hgap hgap0 (by positivity)
    _ ≤ ε / D * D := mul_le_mul_of_nonneg_right hexp hD.le
    _ = ε := by field_simp

/-- The rate for rank `r = k + 2`, for given constants with the conclusion of Theorem 4. -/
theorem rate_of_large_k {n : ℕ} {γ : ℝ} (hn : 0 < n) (hγ : 0 < γ) {ηs cs Cs : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hηsn : (n : ℝ) ≤ ηs) (h256 : 256 / γ ^ 2 ≤ ηs) (hcs : 0 < cs)
    (hcs0 : cs ≤ c0 γ) (hCs : 0 ≤ Cs)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {z : Fin n → E} {e₁ : E} (hd : Separable z γ e₁)
    {lam : ℝ} (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n)
    (hηs : ηs ≤ cs / (lam * log (1 / lam) ^ k))
    {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z (cs / (lam * log (1 / lam) ^ k)) lam (w t))
    (hτ : ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ (cs / (lam * log (1 / lam) ^ k))
        (cs / (lam * log (1 / lam) ^ k) * lam) ‖w 0‖ +
        Cs * log (1 / lam) * (1 + log (cs / (lam * log (1 / lam) ^ k) / n)) ^ k ∧
      P z (cs / (lam * log (1 / lam) ^ k)) (w τ) ≤ theta0 γ (cs / (lam * log (1 / lam) ^ k)) n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℕ}
    (ht : KrateR γ cs Cs k * log (1 / lam) ^ k *
      (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t) :
    F z lam (w t) - Fstar z lam ≤ ε := by
  set η := cs / (lam * log (1 / lam) ^ k) with hηdef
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
  have hΛk1 : 1 ≤ log (1 / lam) ^ k := one_le_pow₀ hΛ1
  have hlam1 : lam ≤ 1 := hlam32.trans (by nlinarith)
  have hη_n : (n : ℝ) ≤ η := hηsn.trans hηs
  have hη1 : 1 ≤ η := hn1.trans hη_n
  have hη0 : 0 < η := by linarith
  have hρc : η * lam * log (1 / lam) ^ k = cs := by
    rw [hηdef]; field_simp
  have hc01 : cs ≤ 1 / 256 := by
    refine hcs0.trans ?_
    unfold c0
    have : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
    linarith
  have hρ : η * lam ≤ cs := by
    have := mul_le_mul_of_nonneg_left hΛk1 (mul_pos hη0 hlam).le
    linarith
  have hρ1 : η * lam ≤ 1 := by linarith
  have hρ2 : η * lam ≤ 1 / 2 := by linarith
  have hηl : η ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
  have hθ : theta0 γ η n = γ ^ 2 / 16 := by
    rw [theta0, min_eq_left (by rw [le_div_iff₀ hn']; linarith), mul_one]
  have hlog : 2 * log (η / theta0 γ η n) ≤ η := by
    rw [hθ]; exact two_log_le hγ (h256.trans hηs)
  obtain ⟨τ, hτb, hτP⟩ := hτ
  obtain ⟨τ0, hτ0, hP0, hnorm0⟩ := entry_first hd hη1 hlam hρ2 hlog hw hτP
  have hW0 := norm_nonneg (w 0)
  have hgap := F_entry_le hd hη_n hlam hρ1 hlam1 hP0 hnorm0
  have hc0 : η * lam * log (1 / lam) ≤ c0 γ := by
    have h1 : log (1 / lam) ≤ log (1 / lam) ^ k := le_self_pow₀ hΛ1 (by omega)
    have := mul_le_mul_of_nonneg_left h1 (mul_pos hη0 hlam).le
    linarith
  have htime := time_le_k (n := n) hγ hγ1 hη1 hn1 hη_n hlam hΛ1 hηl hcs hCs hρc hρ1 hW0 hε hε1
  have hτ0b : (τ0 : ℝ) ≤ τ := by exact_mod_cast hτ0
  have hD0pos : 0 < 290 * (1 + ‖w 0‖ ^ 2) / (γ ^ 2 * lam) := by positivity
  have hlogD : 0 ≤ log (290 * (1 + ‖w 0‖ ^ 2) / (γ ^ 2 * lam) / ε) := by
    apply log_nonneg
    rw [le_div_iff₀ hε]
    have : 1 ≤ 290 * (1 + ‖w 0‖ ^ 2) / (γ ^ 2 * lam) := by
      rw [le_div_iff₀ (by positivity)]
      have : γ ^ 2 * lam ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖w 0‖]
    linarith
  exact decay_after_entry hd hη1 hlam hlam0 hc0 hρ1 hw hP0 hD0pos hε hgap (by linarith) hlogD

/-- **Remark (higher rank).** For data of rank `r ≥ 3`, let `k = r - 2`. There are `η♯_r ≥ n`,
`c♯_r ∈ (0, c₀]` and `K ≥ 0`, depending only on `(n, γ, r)`, such that the following holds in
every complete real inner product space. Let the data satisfy Assumption 1 and have rank `r`, let
`0 < λ ≤ λ₀`, and let `η = c♯_r/(λ Λ^k) ≥ η♯_r`. Then for every `w₀` and `ε ∈ (0, 1]`,
`F(w_t) - F* ≤ ε` for all `t ≥ K Λ^k (Λ + ln(1/ε) + ln(2 + ‖w₀‖))`. -/
theorem remark_highrank (n : ℕ) (γ : ℝ) (r : ℕ) (hn : 0 < n) (hγ : 0 < γ) (hr : 3 ≤ r) :
    ∃ ηs cs K : ℝ, (n : ℝ) ≤ ηs ∧ 0 < cs ∧ cs ≤ c0 γ ∧ 0 ≤ K ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (z : Fin n → E) (e₁ : E), Separable z γ e₁ →
      finrank ℝ (Submodule.span ℝ (Set.range z)) = r →
      ∀ lam : ℝ, 0 < lam → lam ≤ lam0 γ n →
      ηs ≤ cs / (lam * log (1 / lam) ^ (r - 2)) →
      ∀ w : ℕ → E, (∀ t, w (t + 1) = gdStep z (cs / (lam * log (1 / lam) ^ (r - 2))) lam (w t)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ,
        K * log (1 / lam) ^ (r - 2) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t →
        F z lam (w t) - Fstar z lam ≤ ε := by
  obtain ⟨ηs, cs, Cs, hηsn, h256, hcs, hcs0, hCs, H⟩ := theorem4.{u} n γ r hn hγ
  refine ⟨ηs, cs, max 0 (KrateR γ cs Cs (r - 2)), hηsn, hcs, hcs0, le_max_left _ _, ?_⟩
  intro E _ _ _ z e₁ hd hrank lam hlam hlam0 hηs w hw ε hε hε1 t ht
  have hmax : max 1 (r - 2) = r - 2 := max_eq_right (by omega)
  have hlam32 : lam ≤ γ ^ 2 / 32 :=
    (hlam0.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            linarith))
  have hΛ1 : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : lam ≤ 1 / 32 := hlam32.trans (by nlinarith [hd.gamma_le_one])
    have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    linarith [exp_one_lt_d9]
  have hΛ0 : 0 < log (1 / lam) ^ (r - 2) := by positivity
  have hcη : cs / (lam * log (1 / lam) ^ (r - 2)) * lam * log (1 / lam) ^ (max 1 (r - 2)) ≤ cs := by
    rw [hmax]; apply le_of_eq; field_simp
  obtain ⟨τ, hτb, hτP, -⟩ := H E z e₁ hd hrank lam _ hlam hlam0 hηs hcη w hw
  have hS : 0 ≤ log (1 / lam) ^ (r - 2) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) := by
    have : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have : 0 ≤ log (2 + ‖w 0‖) := log_nonneg (by linarith [norm_nonneg (w 0)])
    positivity
  have ht' : KrateR γ cs Cs (r - 2) * log (1 / lam) ^ (r - 2) *
      (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) ≤ t := by
    have := mul_le_mul_of_nonneg_right (le_max_right 0 (KrateR γ cs Cs (r - 2))) hS
    linarith [show max 0 (KrateR γ cs Cs (r - 2)) * log (1 / lam) ^ (r - 2) *
      (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖)) = max 0 (KrateR γ cs Cs (r - 2)) *
      (log (1 / lam) ^ (r - 2) * (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖))) by ring,
      show KrateR γ cs Cs (r - 2) * log (1 / lam) ^ (r - 2) * (log (1 / lam) + log (1 / ε) +
        log (2 + ‖w 0‖)) = KrateR γ cs Cs (r - 2) * (log (1 / lam) ^ (r - 2) *
        (log (1 / lam) + log (1 / ε) + log (2 + ‖w 0‖))) by ring]
  exact rate_of_large_k hn hγ (by omega) hηsn h256 hcs hcs0 hCs hd hlam hlam0 hηs hw
    ⟨τ, hτb, hτP⟩ hε hε1 ht'

end LogReg
