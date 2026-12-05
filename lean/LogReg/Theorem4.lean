/-
Section 7.4: **Theorem 4** (entry from every initialization, data of rank `r`).

The constants are those of the paper:
`η♯_r = n(|B₀| + n + 3 + 32/γ²) + 256/γ²` (any `η♯_r` with `B ≥ max{B₀, n, e}`,
`B⁻⁶ ≤ γ²/32` and `2 ln(η/θ₀) ≤ η` would do),
`c♯_r = min{γ⁴/4096, ε_*/2^k, γ²/(272 n 2^{k₀} (C_b + 1))}` (so `c♯_r ≤ c₀`), and
`C♯_r = 562 n (C_b + 1)/γ²`, with `k = max{1, r-2}`, `k₀ = max{r-2, 0}` and `C_b, B₀, ε_*`
from Lemma 12.

The proof reduces to `w₀ ∈ V` by projecting the trajectory onto `V` (`traj_starProj`), and
replaces `e₁` by its normalized projection onto `V` (`sep_proj`), which needs no maximality
of `γ`. Then `entry_rank_one` or `entry_rank_two` bounds `τ`, and Lemma 6 gives the rest.
-/
import LogReg.Thm4Core

open Real Set Finset Module Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

namespace EntryHyp

variable {z : Fin n → E} {γ : ℝ} {e₁ : E} {η lam : ℝ} (h : EntryHyp z γ e₁ η lam)
include h

/-- `17η/(γA) = 544ηρ/γ⁴ ≤ (1/λ)²`, so `ln(17η/(γA)) ≤ 2Λ`. -/
lemma log_ratio_le : log (17 * η / (γ * (γ ^ 3 / (32 * (η * lam))))) ≤ 2 * log (1 / lam) := by
  have hγ := h.gamma_pos
  have hγ1 := h.gamma_le_one
  have hη := h.eta_pos
  have hl := h.lam_pos
  have hρ := h.rho_pos
  have hn1 := h.one_le_n
  have e : 17 * η / (γ * (γ ^ 3 / (32 * (η * lam)))) = 544 / γ ^ 4 * (η * (η * lam)) := by
    field_simp; ring
  have h1 : η * (η * lam) ≤ 1 / lam := by
    have := h.rho_le_half
    have := h.eta_le_inv
    nlinarith
  have h2 : 544 / γ ^ 4 ≤ 1 / lam := by
    have hlB : lam ≤ (γ ^ 4 / (512 * n)) ^ 2 := h.lam_le.trans (min_le_right _ _)
    rw [div_le_div_iff₀ (by positivity) hl]
    have hγ4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
    have : (γ ^ 4 / (512 * n)) ^ 2 * 544 ≤ γ ^ 4 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (512 * n) ^ 2 / 544 := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      have h4 : 0 ≤ γ ^ 4 := by positivity
      nlinarith [pow_le_one₀ h4 hγ4 (n := 2), sq_nonneg (γ ^ 4)]
    nlinarith
  have h3 : 544 / γ ^ 4 * (η * (η * lam)) ≤ (1 / lam) ^ 2 := by
    rw [sq]; exact mul_le_mul h2 h1 (by positivity) (by positivity)
  rw [e]
  calc log (544 / γ ^ 4 * (η * (η * lam))) ≤ log ((1 / lam) ^ 2) :=
        log_le_log (by positivity) h3
    _ = 2 * log (1 / lam) := by rw [log_pow]; push_cast; ring

/-- `N = 1 + (280n/γ²) ln(17η/(γA)) ≤ 561 n Λ/γ²`. -/
lemma N_le : 1 + 280 * n / γ ^ 2 * log (17 * η / (γ * (γ ^ 3 / (32 * (η * lam))))) ≤
    561 * n * log (1 / lam) / γ ^ 2 := by
  have hγ := h.gamma_pos
  have hγ1 := h.gamma_le_one
  have hn1 := h.one_le_n
  have hΛ := h.one_le_Lam
  have h1 := mul_le_mul_of_nonneg_left h.log_ratio_le (by positivity : (0 : ℝ) ≤ 280 * n / γ ^ 2)
  have h2 : 1 ≤ n * log (1 / lam) / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : γ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have e : 280 * n / γ ^ 2 * (2 * log (1 / lam)) = 560 * (n * log (1 / lam) / γ ^ 2) := by ring
  have e2 : 561 * n * log (1 / lam) / γ ^ 2 = 561 * (n * log (1 / lam) / γ ^ 2) := by ring
  linarith

lemma log_B_le : log (η / n) ≤ log (1 / lam) := by
  apply log_le_log (by have := h.eta_pos; have := h.n_pos; positivity)
  exact (div_le_self h.eta_pos.le h.one_le_n).trans h.eta_le_inv

lemma one_add_log_B_le : 1 + log (η / n) ≤ 2 * log (1 / lam) := by
  have := h.log_B_le; have := h.one_le_Lam; linarith

lemma one_le_one_add_log_B : 1 ≤ 1 + log (η / n) := by
  have : 0 ≤ log (η / n) := log_nonneg (by rw [le_div_iff₀ h.n_pos]; linarith [h.n_le_eta])
  linarith

end EntryHyp

lemma entryT1_mono {γ η ρ W W' : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hρ : 0 < ρ) (hW : 0 ≤ W)
    (hWW : W ≤ W') : entryT1 γ η ρ W ≤ entryT1 γ η ρ W' := by
  unfold entryT1
  have h1 : 2 + 512 * ρ * W / γ ^ 4 + γ * W / (12 * η) ≤ 2 + 512 * ρ * W' / γ ^ 4 + γ * W' / (12 * η) := by
    have : 512 * ρ * W / γ ^ 4 ≤ 512 * ρ * W' / γ ^ 4 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have : γ * W / (12 * η) ≤ γ * W' / (12 * η) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have h2 := log_le_log (by positivity) h1
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 / ρ)
  linarith

/-! ### Arithmetic for the constants -/

/-- `η ≥ 256/γ²` gives `2 ln(η/θ₀) ≤ η` for `θ₀ = γ²/16`. -/
lemma two_log_le {γ η : ℝ} (hγ : 0 < γ) (hη256 : 256 / γ ^ 2 ≤ η) :
    2 * log (η / (γ ^ 2 / 16)) ≤ η := by
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hη256
  have hy0 : 0 < η / (γ ^ 2 / 16) := by positivity
  have hη_y : η = γ ^ 2 * (η / (γ ^ 2 / 16)) / 16 := by field_simp
  have hηγ : 256 ≤ η * γ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hη256; linarith
  have hy4096 : (64 / γ ^ 2) ^ 2 ≤ η / (γ ^ 2 / 16) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith
  have hs : 64 / γ ^ 2 ≤ sqrt (η / (γ ^ 2 / 16)) := by
    calc 64 / γ ^ 2 = sqrt ((64 / γ ^ 2) ^ 2) := (sqrt_sq (by positivity)).symm
      _ ≤ sqrt (η / (γ ^ 2 / 16)) := sqrt_le_sqrt hy4096
  have hs' : 64 ≤ sqrt (η / (γ ^ 2 / 16)) * γ ^ 2 := (div_le_iff₀ (by positivity)).1 hs
  have h1 := log_le_two_sqrt hy0
  have hsy := mul_self_sqrt hy0.le
  have h2 : 64 * sqrt (η / (γ ^ 2 / 16)) ≤ γ ^ 2 * (η / (γ ^ 2 / 16)) := by
    calc 64 * sqrt (η / (γ ^ 2 / 16)) ≤ (sqrt (η / (γ ^ 2 / 16)) * γ ^ 2) * sqrt (η / (γ ^ 2 / 16)) :=
          mul_le_mul_of_nonneg_right hs' (sqrt_nonneg _)
      _ = γ ^ 2 * (sqrt (η / (γ ^ 2 / 16)) * sqrt (η / (γ ^ 2 / 16))) := by ring
      _ = γ ^ 2 * (η / (γ ^ 2 / 16)) := by rw [hsy]
  linarith

/-- The thresholds on `B` from `B ≥ |B₀| + n + 3 + 32/γ²`. -/
lemma B_facts {γ B B0 : ℝ} (hγ : 0 < γ) (hn1 : (1 : ℝ) ≤ n)
    (hB : |B0| + n + 3 + 32 / γ ^ 2 ≤ B) :
    B0 ≤ B ∧ (n : ℝ) ≤ B ∧ exp 1 ≤ B ∧ 1 / B ^ 6 ≤ γ ^ 2 / 32 := by
  have h0 := abs_nonneg B0
  have h1 := le_abs_self B0
  have h2 : 0 ≤ 32 / γ ^ 2 := by positivity
  have hB1 : 1 ≤ B := by linarith
  refine ⟨by linarith, by linarith, by linarith [exp_one_lt_d9], ?_⟩
  have h32 : 32 / γ ^ 2 ≤ B := by linarith
  have h6 : B ≤ B ^ 6 := le_self_pow₀ hB1 (by norm_num)
  calc 1 / B ^ 6 ≤ 1 / B := one_div_le_one_div_of_le (by positivity) h6
    _ ≤ 1 / (32 / γ ^ 2) := one_div_le_one_div_of_le (by positivity) h32
    _ = γ ^ 2 / 32 := by field_simp

/-- `ε = ρ ℓ_* ≤ γ²/(272n)` from `ρΛ^k ≤ c♯ ≤ γ²/(272n 2^{k₀}(C_b+1))`. -/
lemma eps_le {ρ Λ L Cb cs γ : ℝ} {k k0 : ℕ} (hn : (0 : ℝ) < n) (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hΛ1 : 1 ≤ Λ) (hCb : 0 ≤ Cb) (hkk : k0 ≤ k) (hL1 : 1 ≤ L) (hL : L ≤ 2 * Λ)
    (hρΛk : ρ * Λ ^ k ≤ cs) (hcs3 : cs ≤ γ ^ 2 / (272 * n * 2 ^ k0 * (Cb + 1))) :
    ρ * (Cb * L ^ k0) ≤ γ ^ 2 / (272 * n) := by
  have hpowB : L ^ k0 ≤ 2 ^ k0 * Λ ^ k0 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hL k0
  have hΛk : Λ ^ k0 ≤ Λ ^ k := pow_le_pow_right₀ hΛ1 hkk
  have h1 : ρ * (Cb * L ^ k0) ≤ Cb * 2 ^ k0 * (ρ * Λ ^ k) := by
    have a := mul_le_mul_of_nonneg_left hpowB (by positivity : (0 : ℝ) ≤ ρ * Cb)
    have b := mul_le_mul_of_nonneg_left hΛk (by positivity : (0 : ℝ) ≤ ρ * Cb * 2 ^ k0)
    calc ρ * (Cb * L ^ k0) = ρ * Cb * L ^ k0 := by ring
      _ ≤ ρ * Cb * (2 ^ k0 * Λ ^ k0) := a
      _ = ρ * Cb * 2 ^ k0 * Λ ^ k0 := by ring
      _ ≤ ρ * Cb * 2 ^ k0 * Λ ^ k := b
      _ = Cb * 2 ^ k0 * (ρ * Λ ^ k) := by ring
  have h3 : Cb * 2 ^ k0 * (ρ * Λ ^ k) ≤ Cb * 2 ^ k0 * cs :=
    mul_le_mul_of_nonneg_left hρΛk (by positivity)
  have h4 := mul_le_mul_of_nonneg_left hcs3 (by positivity : (0 : ℝ) ≤ Cb * 2 ^ k0)
  have e : Cb * 2 ^ k0 * (γ ^ 2 / (272 * n * 2 ^ k0 * (Cb + 1))) =
      Cb / (Cb + 1) * (γ ^ 2 / (272 * n)) := by field_simp
  have h5 : Cb / (Cb + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h6 : Cb / (Cb + 1) * (γ ^ 2 / (272 * n)) ≤ γ ^ 2 / (272 * n) :=
    mul_le_of_le_one_left (by positivity) h5
  linarith

/-- `ρ(1 + ln B)^{max{1, r-3}} ≤ ε_*` from `ρΛ^k ≤ c♯ ≤ ε_*/2^k`. -/
lemma epss_le {ρ Λ L cs εs : ℝ} {j k : ℕ} (hρ : 0 ≤ ρ) (hL1 : 1 ≤ L) (hL : L ≤ 2 * Λ)
    (hjk : j ≤ k) (hρΛk : ρ * Λ ^ k ≤ cs) (hcs2 : cs ≤ εs / 2 ^ k) : ρ * L ^ j ≤ εs := by
  have h1 : L ^ j ≤ 2 ^ k * Λ ^ k := by
    refine (pow_le_pow_right₀ hL1 hjk).trans ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hL k
  have h2 := mul_le_mul_of_nonneg_left h1 hρ
  have h4 : 2 ^ k * (ρ * Λ ^ k) ≤ 2 ^ k * (εs / 2 ^ k) :=
    mul_le_mul_of_nonneg_left (hρΛk.trans hcs2) (by positivity)
  have e : (2 : ℝ) ^ k * (εs / 2 ^ k) = εs := by field_simp
  have e2 : ρ * (2 ^ k * Λ ^ k) = 2 ^ k * (ρ * Λ ^ k) := by ring
  linarith

/-- The bound on `τ` in rank `≥ 2`: `t₁' + ⌊N(ℓ_* + 1)⌋ ≤ t₁ + C♯ Λ (1 + ln B)^{k₀}`. -/
lemma tau_le_two {t1 t1' N Λ L Cb γ : ℝ} {k0 : ℕ} (hn1 : (1 : ℝ) ≤ n) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hΛ1 : 1 ≤ Λ) (hL1 : 1 ≤ L) (hCb : 0 ≤ Cb) (ht1 : t1' ≤ t1 + 1)
    (hN : N ≤ 561 * n * Λ / γ ^ 2) :
    t1' + (⌊N * (Cb * L ^ k0 + 1)⌋₊ : ℝ) ≤ t1 + 562 * n * (Cb + 1) / γ ^ 2 * Λ * L ^ k0 := by
  have hpow1 : 1 ≤ L ^ k0 := one_le_pow₀ hL1
  have hℓ1 : Cb * L ^ k0 + 1 ≤ (Cb + 1) * L ^ k0 := by nlinarith
  have hℓ0 : 0 ≤ Cb * L ^ k0 + 1 := by positivity
  have hfloor : (⌊N * (Cb * L ^ k0 + 1)⌋₊ : ℝ) ≤ 561 * n * Λ / γ ^ 2 * ((Cb + 1) * L ^ k0) := by
    rcases le_or_gt 0 (N * (Cb * L ^ k0 + 1)) with h0 | h0
    · refine (Nat.floor_le h0).trans ?_
      calc N * (Cb * L ^ k0 + 1) ≤ 561 * n * Λ / γ ^ 2 * (Cb * L ^ k0 + 1) :=
            mul_le_mul_of_nonneg_right hN hℓ0
        _ ≤ _ := mul_le_mul_of_nonneg_left hℓ1 (by positivity)
    · rw [Nat.floor_eq_zero.2 (by linarith)]; push_cast; positivity
  have hone : 1 ≤ n * Λ / γ ^ 2 * ((Cb + 1) * L ^ k0) := by
    have h1 : 1 ≤ n * Λ / γ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : γ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 : 1 ≤ (Cb + 1) * L ^ k0 := by nlinarith
    nlinarith
  have e : 562 * n * (Cb + 1) / γ ^ 2 * Λ * L ^ k0 =
      561 * n * Λ / γ ^ 2 * ((Cb + 1) * L ^ k0) + n * Λ / γ ^ 2 * ((Cb + 1) * L ^ k0) := by
    field_simp; ring
  linarith

/-- `C♯ Λ (1 + ln B)^{k₀} ≥ 1`. -/
lemma Cs_ge_one {Λ L Cb γ : ℝ} {k0 : ℕ} (hn1 : (1 : ℝ) ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ1 : 1 ≤ Λ) (hL1 : 1 ≤ L) (hCb : 0 ≤ Cb) :
    1 ≤ 562 * n * (Cb + 1) / γ ^ 2 * Λ * L ^ k0 := by
  have hpow1 : 1 ≤ L ^ k0 := one_le_pow₀ hL1
  have h1 : 1 ≤ 562 * n * (Cb + 1) / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : γ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : 1 ≤ 562 * n * (Cb + 1) / γ ^ 2 * Λ := by nlinarith
  nlinarith

/-- Data of positive size have rank at least one. -/
lemma rank_pos {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) :
    1 ≤ finrank ℝ (dataSpan z) := by
  rw [Submodule.one_le_finrank_iff]
  intro h0
  have hz : z ⟨0, hd.n_pos⟩ ∈ dataSpan z := z_mem_span _
  rw [h0, Submodule.mem_bot] at hz
  have := hd.sep ⟨0, hd.n_pos⟩
  rw [hz, inner_zero_left] at this
  linarith [hd.gamma_pos]

universe u

/-! ### The entry time, with given constants -/

/-- The entry bound of Theorem 4, for given constants `C_b, B₀, ε_*` (with the conclusion
`H` of Lemma 12) and `c♯` satisfying its three bounds. -/
theorem entry_bound {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {r : ℕ}
    (hr : finrank ℝ (dataSpan z) = r) {Cb B0 εs cs : ℝ} (hCb : 0 ≤ Cb)
    (H : ∀ (g : Traj E n), g.r = r → g.γ = γ → 2 ≤ g.r → B0 ≤ g.B →
      g.ρ * (1 + log g.B) ^ (max 1 (g.r - 3)) ≤ εs →
      g.ρ * (Cb * (1 + log g.B) ^ (g.r - 2)) ≤ γ ^ 2 / (272 * n) →
      ∀ (T ta tb : ℕ) (A : ℝ), g.L12 T ta tb A →
      ((tb - ta : ℕ) : ℝ) ≤ (1 + 280 * n / γ ^ 2 * log (17 * g.η / (γ * A))) *
        (Cb * (1 + log g.B) ^ (g.r - 2) + 1))
    (hcs1 : cs ≤ γ ^ 4 / 4096) (hcs2 : cs ≤ εs / 2 ^ (max 1 (r - 2)))
    (hcs3 : cs ≤ γ ^ 2 / (272 * n * 2 ^ (r - 2) * (Cb + 1)))
    {lam η : ℝ} (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hη_n : (n : ℝ) ≤ η)
    (hB0 : B0 ≤ η / n) (hBn : (n : ℝ) ≤ η / n) (hBe : exp 1 ≤ η / n)
    (hB6 : 1 / (η / n) ^ 6 ≤ γ ^ 2 / 32) (hη256 : 256 / γ ^ 2 ≤ η)
    (hc : η * lam * log (1 / lam) ^ (max 1 (r - 2)) ≤ cs)
    {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ τ : ℕ, (τ : ℝ) ≤ entryT1 γ η (η * lam) ‖w 0‖ +
        562 * n * (Cb + 1) / γ ^ 2 * log (1 / lam) * (1 + log (η / n)) ^ (r - 2) ∧
      P z η (w τ) ≤ theta0 γ η n := by
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hn' : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hd.n_pos
  have hη0 : 0 < η := lt_of_lt_of_le hn' hη_n
  have hρ0 : 0 < η * lam := mul_pos hη0 hlam
  have hlam32 : lam ≤ γ ^ 2 / 32 :=
    (hlam0.trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have hΛ1 : 1 ≤ log (1 / lam) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : lam ≤ 1 / 32 := hlam32.trans (by nlinarith)
    have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    linarith [exp_one_lt_d9]
  have hρΛ : η * lam * log (1 / lam) ≤ cs := by
    have := mul_le_mul_of_nonneg_left (le_self_pow₀ hΛ1 (show max 1 (r - 2) ≠ 0 by omega)) hρ0.le
    linarith
  have hθ : theta0 γ η n = γ ^ 2 / 16 := by
    rw [theta0, min_eq_left (by rw [le_div_iff₀ hn']; linarith), mul_one]
  have hlog : 2 * log (η / theta0 γ η n) ≤ η := by rw [hθ]; exact two_log_le hγ hη256
  have hρ4096 : η * lam ≤ γ ^ 4 / (4096 * log (1 / lam)) := by
    rw [le_div_iff₀ (by positivity)]
    have := hρΛ.trans hcs1
    linarith [show η * lam * (4096 * log (1 / lam)) = 4096 * (η * lam * log (1 / lam)) by ring]
  -- Step 1: the projected separator and the projected trajectory
  obtain ⟨hdu, hu⟩ := sep_proj hd
  have hw' : ∀ t, (dataSpan z).starProjection (w (t + 1)) =
      gdStep z η lam ((dataSpan z).starProjection (w t)) := fun t => traj_starProj hw t
  have hw'0 : (dataSpan z).starProjection (w 0) ∈ dataSpan z :=
    Submodule.starProjection_apply_mem _ _
  have hEH : EntryHyp z γ (‖(dataSpan z).starProjection e₁‖⁻¹ • (dataSpan z).starProjection e₁)
      η lam := ⟨hdu, hlam, hlam0, hη_n, hρ4096, hlog⟩
  have ht1 : entryT1 γ η (η * lam) ‖(dataSpan z).starProjection (w 0)‖ ≤
      entryT1 γ η (η * lam) ‖w 0‖ :=
    entryT1_mono hγ hη0 hρ0 (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _)
  have ht1pos : 0 ≤ entryT1 γ η (η * lam) ‖(dataSpan z).starProjection (w 0)‖ := by
    unfold entryT1
    have : 0 ≤ 512 * (η * lam) * ‖(dataSpan z).starProjection (w 0)‖ / γ ^ 4 := by positivity
    have : 0 ≤ γ * ‖(dataSpan z).starProjection (w 0)‖ / (12 * η) := by positivity
    have := log_nonneg (show (1 : ℝ) ≤ 2 + 512 * (η * lam) *
      ‖(dataSpan z).starProjection (w 0)‖ / γ ^ 4 +
        γ * ‖(dataSpan z).starProjection (w 0)‖ / (12 * η) by linarith)
    positivity
  have hceil : (⌈entryT1 γ η (η * lam) ‖(dataSpan z).starProjection (w 0)‖⌉₊ : ℝ) ≤
      entryT1 γ η (η * lam) ‖w 0‖ + 1 :=
    (Nat.ceil_lt_add_one ht1pos).le.trans (by linarith)
  have hL1 := hEH.one_le_one_add_log_B
  have hPw : ∀ t, P z η ((dataSpan z).starProjection (w t)) = P z η (w t) :=
    fun t => P_starProj η (w t)
  have hr1 : 1 ≤ r := hr ▸ rank_pos hd
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · -- rank one
    obtain ⟨τ, hτ, hP⟩ := hEH.entry_rank_one (w := fun t => (dataSpan z).starProjection (w t)) hw' (by rw [hr]; omega) hu hw'0
    refine ⟨τ, ?_, by rw [← hPw]; exact hP⟩
    have h1 : (τ : ℝ) ≤ ⌈entryT1 γ η (η * lam) ‖(dataSpan z).starProjection (w 0)‖⌉₊ := by
      exact_mod_cast hτ
    have := Cs_ge_one (k0 := r - 2) hn1 hγ hγ1 hΛ1 hL1 hCb
    linarith
  · -- rank at least two: Lemma 12
    have hρcs : η * lam ≤ cs := by
      have := mul_le_mul_of_nonneg_left hΛ1 hρ0.le; linarith
    have hρ272 : η * lam ≤ γ ^ 2 / (272 * n) := by
      refine hρcs.trans (hcs3.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_))
      have : (1 : ℝ) ≤ 2 ^ (r - 2) * (Cb + 1) := by
        have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := r - 2); nlinarith
      nlinarith
    have hε := eps_le (k := max 1 (r - 2)) hn' hγ hρ0.le hΛ1 hCb (by omega) hL1
      hEH.one_add_log_B_le hc hcs3
    have hεs := epss_le (j := max 1 (r - 3)) hρ0.le hL1 hEH.one_add_log_B_le (by omega) hc hcs2
    obtain ⟨τ, hτ, hP⟩ := hEH.entry_rank_two (w := fun t => (dataSpan z).starProjection (w t)) hw' (by rw [hr]; exact hr2) hw'0
      (fun g hz => H g (by rw [← hr]; show finrank ℝ (Submodule.span ℝ (Set.range g.z)) = _; rw [hz]))
      hB0 hBn hBe hB6 hρ272 (by rw [hr]; exact hε) (by rw [hr]; exact hεs)
    refine ⟨τ, ?_, by rw [← hPw]; exact hP⟩
    rw [hr] at hτ
    have hτ' : (τ : ℝ) ≤ (⌈entryT1 γ η (η * lam) ‖(dataSpan z).starProjection (w 0)‖⌉₊ : ℝ) +
        (⌊(1 + 280 * n / γ ^ 2 * log (17 * η / (γ * (γ ^ 3 / (32 * (η * lam)))))) *
          (Cb * (1 + log (η / n)) ^ (r - 2) + 1)⌋₊ : ℝ) := by exact_mod_cast hτ
    have := tau_le_two (k0 := r - 2) hn1 hγ hγ1 hΛ1 hL1 hCb hceil hEH.N_le
    linarith

/-- **Lemma 6 after the entry.** If `P(w_τ) ≤ θ₀` at some `τ ≤ X` and `ηλΛ ≤ c₀`, then the
first entry time is at most `X`, `F(w_t)` is non-increasing after it, and `w_t` converges to
the minimizer of `F`. -/
theorem finish_entry {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {lam η X : ℝ} (hlam : 0 < lam)
    (hlam0 : lam ≤ lam0 γ n) (hη_n : (n : ℝ) ≤ η) (hc0 : η * lam * log (1 / lam) ≤ c0 γ)
    {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) {τ : ℕ} (hτ : (τ : ℝ) ≤ X)
    (hP : P z η (w τ) ≤ theta0 γ η n) :
    ∃ τ : ℕ, (τ : ℝ) ≤ X ∧
      P z η (w τ) ≤ theta0 γ η n ∧ (∀ t < τ, theta0 γ η n < P z η (w t)) ∧
      (∀ t, τ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t)) ∧
      ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hd.n_pos
  have hη0 : 0 < η := lt_of_lt_of_le (by linarith) hη_n
  obtain ⟨-, hK1, hK2, hK4⟩ := standing_gen hd hlam hlam0 hη0 hc0
  classical
  have hex : ∃ t, P z η (w t) ≤ theta0 γ η n := ⟨τ, hP⟩
  have hτ0 : Nat.find hex ≤ τ := Nat.find_min' hex hP
  have hP0 := Nat.find_spec hex
  have hmin : ∀ t < Nat.find hex, theta0 γ η n < P z η (w t) := fun t ht =>
    not_le.1 (Nat.find_min hex ht)
  obtain ⟨-, hmono, -, ws, hws, hlim⟩ :=
    lemma6_trajectory hd (hn1.trans hη_n) hlam hK1 hK2 hK4 w hw (Nat.find hex) hP0
  have hτ0' : ((Nat.find hex : ℕ) : ℝ) ≤ τ := by exact_mod_cast hτ0
  exact ⟨Nat.find hex, hτ0'.trans hτ, hP0, hmin, hmono, ws, hws, hlim⟩

/-- **Theorem 4 (entry from every initialization, data of rank `r`).** For `n ≥ 1`,
`γ ∈ (0, 1]` and `r` there are `η♯_r ≥ n`, `c♯_r ∈ (0, c₀]` and `C♯_r < ∞`, depending only on
`(n, γ, r)`, such that the following holds in every complete real inner product space. Let the
data satisfy Assumption 1 (without maximality of `γ`) and have rank `r`, let `0 < λ ≤ λ₀`,
let `w₀` be arbitrary, and let `η ≥ η♯_r` with `ηλ (ln(1/λ))^{max{1, r-2}} ≤ c♯_r`. Then GD
enters the stable set at the first entry time `τ = inf{t : P(w_t) ≤ θ₀}`, with
`τ ≤ t₁ + C♯_r Λ (1 + ln B)^{max{r-2, 0}}`, `F(w_t)` is non-increasing for `t ≥ τ`, and `w_t`
converges to the minimizer of `F`. Also `η♯_r ≥ 256/γ²`. -/
theorem theorem4 (n : ℕ) (γ : ℝ) (r : ℕ) (hn : 0 < n) (hγ : 0 < γ) :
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
        ∃ wstar : E, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) := by
  obtain ⟨Cb, B0, εs, hCb, hεs, H12⟩ := lemma12.{u} n γ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcs_pos : 0 < min (γ ^ 4 / 4096) (min (εs / 2 ^ (max 1 (r - 2)))
      (γ ^ 2 / (272 * n * 2 ^ (r - 2) * (Cb + 1)))) :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηsn : (n : ℝ) ≤ n * (|B0| + n + 3 + 32 / γ ^ 2) + 256 / γ ^ 2 := by
    have : 1 ≤ |B0| + n + 3 + 32 / γ ^ 2 := by
      have := abs_nonneg B0; have : 0 ≤ 32 / γ ^ 2 := by positivity
      linarith
    have : (n : ℝ) * 1 ≤ n * (|B0| + n + 3 + 32 / γ ^ 2) := mul_le_mul_of_nonneg_left this hn'.le
    have : 0 ≤ 256 / γ ^ 2 := by positivity
    linarith
  refine ⟨n * (|B0| + n + 3 + 32 / γ ^ 2) + 256 / γ ^ 2,
    min (γ ^ 4 / 4096) (min (εs / 2 ^ (max 1 (r - 2))) (γ ^ 2 / (272 * n * 2 ^ (r - 2) * (Cb + 1)))),
    562 * n * (Cb + 1) / γ ^ 2, hηsn, ?_, hcs_pos, ?_, by positivity, ?_⟩
  · have : 0 ≤ n * (|B0| + n + 3 + 32 / γ ^ 2) := by
      have := abs_nonneg B0; positivity
    linarith
  · unfold c0
    refine (min_le_left _ _).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  intro E _ _ _ z e₁ hd hr lam η hlam hlam0 hηη hc w hw
  have hη_n : (n : ℝ) ≤ η := hηsn.trans hηη
  have hη0 : 0 < η := lt_of_lt_of_le hn' hη_n
  have hB : |B0| + n + 3 + 32 / γ ^ 2 ≤ η / n := by
    rw [le_div_iff₀ hn']
    have : 0 ≤ 256 / γ ^ 2 := by positivity
    linarith
  have hη256 : 256 / γ ^ 2 ≤ η := by
    have : 0 ≤ n * (|B0| + n + 3 + 32 / γ ^ 2) := by
      have := abs_nonneg B0; positivity
    linarith
  obtain ⟨hB0, hBn, hBe, hB6⟩ := B_facts hγ hn1 hB
  obtain ⟨τ, hτ, hP⟩ := entry_bound hd hr hCb (fun g _ => H12 E g) (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    hlam hlam0 hη_n hB0 hBn hBe hB6 hη256 hc hw
  -- Lemma 6: the stable set
  have hc0 : η * lam * log (1 / lam) ≤ c0 γ := by
    have hlam32 : lam ≤ γ ^ 2 / 32 :=
      (hlam0.trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    have hΛ1 : 1 ≤ log (1 / lam) := by
      rw [le_log_iff_exp_le (by positivity)]
      have : lam ≤ 1 / 32 := hlam32.trans (by nlinarith [hd.gamma_le_one])
      have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
      linarith [exp_one_lt_d9]
    have h1 := mul_le_mul_of_nonneg_left (le_self_pow₀ hΛ1 (show max 1 (r - 2) ≠ 0 by omega))
      (mul_pos hη0 hlam).le
    have h2 : min (γ ^ 4 / 4096) (min (εs / 2 ^ (max 1 (r - 2)))
        (γ ^ 2 / (272 * n * 2 ^ (r - 2) * (Cb + 1)))) ≤ γ ^ 4 / 4096 := min_le_left _ _
    unfold c0
    have : γ ^ 4 / 4096 ≤ γ ^ 4 / 256 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    linarith
  exact finish_entry hd hlam hlam0 hη_n hc0 hw hτ hP

end LogReg
