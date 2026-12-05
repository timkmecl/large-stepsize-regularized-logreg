/-
Proposition 13, Lemmas 11 and 12 with explicit constants for rank at most three.

The blocks of Lemma 12 are auxiliary processes with parameters `(m, γ/2, γ²/32, 17n/γ, 1)`,
`m ≤ n`, of rank at most two, and their phases are rank-one processes with parameters
`(m', γ/2, γ²/64, 34n/γ, 2)`. With `B ≥ 16384 n/γ⁴` and `ρ(1 + ln B) ≤ ε_*` (`eps3`):

* `big_expl`: all thresholds on `B` used in Steps 2–8 of Lemma 11 hold (`Big`).
* `rank_one_expl`: a rank-one process lasts at most `1367 ℓ_γ/γ⁴` steps.
* `aux_expl`: a block (rank `≤ 2`) lasts at most `C_b (1 + ln B)^{r-1}` steps, with
  `C_b = 1.8·10⁵ (1 + ln n) ℓ_γ/γ⁶`.
* `lemma12_expl`: Lemma 12 for `2 ≤ r ≤ 3` with these constants.
-/
import LogReg.Prop13Num

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

namespace AuxProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `D = 1 + 4352 n/γ⁴` for the block parameters. -/
lemma D_block (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    D (γ / 2) (γ ^ 2 / 32) (17 * n / γ) 1 = 1 + 4352 * n / γ ^ 4 := by
  unfold D; field_simp; ring

/-- Consequences of `B ≥ 16384 n/γ⁴`. -/
lemma B_bounds {n : ℕ} {γ B : ℝ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hB : Bexp n γ ≤ B) :
    16384 * (n : ℝ) ≤ B * γ ^ 4 ∧ (n : ℝ) ≤ B ∧ 16384 ≤ B ∧ 16384 * (n : ℝ) ≤ B * γ ^ 3 ∧
      16384 * (n : ℝ) ≤ B * γ ^ 2 ∧ 16384 * (n : ℝ) ≤ B * γ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have h1 : 16384 * (n : ℝ) ≤ B * γ ^ 4 := by
    unfold Bexp at hB; rwa [div_le_iff₀ (by positivity)] at hB
  have hB0 : 0 ≤ B := by
    have : 0 < B * γ ^ 4 := by linarith
    by_contra h; push Not at h
    have : B * γ ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
    linarith
  have h43 : γ ^ 4 ≤ γ ^ 3 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
  have h32 : γ ^ 3 ≤ γ ^ 2 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
  have h21 : γ ^ 2 ≤ γ := by nlinarith
  have a3 := mul_le_mul_of_nonneg_left h43 hB0
  have a2 := mul_le_mul_of_nonneg_left h32 hB0
  have a1 := mul_le_mul_of_nonneg_left h21 hB0
  have hBn : 16384 * (n : ℝ) ≤ B := by
    have := mul_le_mul_of_nonneg_left h4 hB0; linarith
  refine ⟨h1, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **The thresholds on `B` for a block.** -/
lemma big_expl {n m : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hm : m ≤ n) (hγ1 : γ ≤ 1)
    (p : AuxProcess E m (γ / 2) (γ ^ 2 / 32) (17 * n / γ) 1) (hB : Bexp n γ ≤ p.B) :
    p.Big := by
  have hγ : 0 < γ := by have := p.mu_pos; linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  obtain ⟨h4, hBn, hB16, h3, h2, h1⟩ := B_bounds hn hγ hγ1 hB
  have hB1 := p.one_le_B
  have hBp := p.B_pos
  have hγ4 : 0 < γ ^ 4 := by positivity
  have hD := D_block n hγ
  refine ⟨hm'.trans hBn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `m/B¹¹ ≤ n/B < γ²/32`
    refine lt_of_le_of_lt (div_pow_le_div hB1 (Nat.cast_nonneg m) (by norm_num)) ?_
    rw [div_lt_iff₀ hBp]; nlinarith
  · refine (div_pow_le_div hB1 zero_le_one (by norm_num)).trans ?_
    rw [div_le_iff₀ hBp]; nlinarith
  · -- `34n/γ ≤ γ² B/32 ≤ γ² B⁵/32`
    have h5 : p.B ≤ p.B ^ 5 := le_self_pow₀ hB1 (by norm_num)
    have : (1 + 1) * (17 * n / γ) ≤ γ ^ 2 / 32 * p.B := by
      rw [show (1 + 1) * (17 * (n : ℝ) / γ) = 34 * n / γ by ring, div_le_iff₀ hγ]
      nlinarith
    have : γ ^ 2 / 32 * p.B ≤ γ ^ 2 / 32 * p.B ^ 5 :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    linarith
  · -- `D ≤ B/3`
    rw [hD]
    refine lt_of_le_of_lt (div_pow_le_div hB1 (by positivity) (by norm_num)) ?_
    rw [div_lt_iff₀ hBp]
    have : 4352 * (n : ℝ) / γ ^ 4 ≤ p.B / 3 := by
      rw [div_le_iff₀ hγ4]; nlinarith
    linarith
  · -- `4D/B⁵ ≤ 4D/B² ≤ (4/3)/B ≤ γ/2`
    rw [hD]
    have hD3 : 1 + 4352 * (n : ℝ) / γ ^ 4 ≤ p.B / 3 := by
      have : 4352 * (n : ℝ) / γ ^ 4 ≤ p.B / 3 - 1 := by
        rw [div_le_iff₀ hγ4]; nlinarith
      linarith
    have h25 : p.B ^ 2 ≤ p.B ^ 5 := pow_le_pow_right₀ hB1 (by norm_num)
    have hD0 : 0 ≤ 4 * (1 + 4352 * (n : ℝ) / γ ^ 4) := by positivity
    calc 4 * (1 + 4352 * (n : ℝ) / γ ^ 4) / p.B ^ 5 ≤ 4 * (1 + 4352 * (n : ℝ) / γ ^ 4) / p.B ^ 2 :=
          div_le_div_of_nonneg_left hD0 (by positivity) h25
      _ ≤ 4 * (p.B / 3) / p.B ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 4 / (3 * p.B) := by field_simp
      _ ≤ γ / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · refine (div_pow_le_div hB1 zero_le_one (by norm_num)).trans ?_
    rw [div_le_iff₀ hBp]; nlinarith

/-- **Rank one, explicitly.** A rank-one process with `μ = γ/2`, `c ≥ γ²/64`, `E ≤ 2`,
`m ≤ n`, `B ≥ 16384 n/γ⁴` and `ρ(1 + ln B) ≤ ε_*` lasts at most `1367 ℓ_γ/γ⁴` steps. -/
theorem rank_one_expl {n m : ℕ} {γ cl Q Eb : ℝ} (hn : 1 ≤ n) (hm : m ≤ n) (hγ1 : γ ≤ 1)
    (hcl : γ ^ 2 / 64 ≤ cl) (hEb : Eb ≤ 2) (p : AuxProcess E m (γ / 2) cl Q Eb) (hr : p.r = 1)
    (hB : Bexp n γ ≤ p.B) (hρT : p.ρ * p.T ≤ 1 / 2) (hε : p.ρ * (1 + log p.B) ≤ eps3 n γ) :
    (p.T : ℝ) ≤ Cph γ := by
  have hγ : 0 < γ := by have := p.mu_pos; linarith
  have hcl0 : 0 < cl := lt_of_lt_of_le (by positivity) hcl
  have hEb0 := p.Eb_nonneg
  obtain ⟨h4, -, -, -, -, -⟩ := B_bounds hn hγ hγ1 hB
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : B0rank1 (γ / 2) cl Eb ≤ p.B := by
    unfold B0rank1
    have h1 : 2 * Eb / (γ / 2 * cl) ≤ 512 / γ ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : γ ^ 3 / 128 ≤ γ / 2 * cl := by
        have := mul_le_mul_of_nonneg_left hcl (by positivity : (0 : ℝ) ≤ γ / 2)
        nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - Eb) (by positivity : (0 : ℝ) ≤ γ ^ 3)]
    have h2 : 1 + 512 / γ ^ 3 ≤ p.B := by
      have hγ3 : γ ^ 3 ≤ 1 := pow_le_one₀ hγ.le hγ1
      have : 512 / γ ^ 3 ≤ p.B - 1 := by
        rw [div_le_iff₀ (by positivity)]
        have : γ ^ 4 ≤ γ ^ 3 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
        nlinarith
      linarith
    linarith
  exact (p.rank_one hr hB0 hρT (hε.trans (eps3_le_epsRank1 hn hm hγ hγ1 hcl))).trans
    (Crank1_le hγ hγ1 hcl)

/-- **Lemma 11 for the blocks, explicitly.** A process with parameters
`(m, γ/2, γ²/32, 17n/γ, 1)`, `m ≤ n`, rank `r ≤ 2`, `B ≥ 16384 n/γ⁴`, `ρT ≤ 1/2` and
`ρ(1 + ln B) ≤ ε_*` has `T ≤ C_b (1 + ln B)^{r-1}`. -/
theorem aux_expl {n m : ℕ} {γ : ℝ} (hn : 1 ≤ n) (hm : m ≤ n) (hγ1 : γ ≤ 1)
    (p : AuxProcess E m (γ / 2) (γ ^ 2 / 32) (17 * n / γ) 1) (hr : p.r ≤ 2)
    (hB : Bexp n γ ≤ p.B) (hρT : p.ρ * p.T ≤ 1 / 2) (hε : p.ρ * (1 + log p.B) ≤ eps3 n γ) :
    (p.T : ℝ) ≤ Cb3 n γ * (1 + log p.B) ^ (p.r - 1) := by
  have hγ : 0 < γ := by have := p.mu_pos; linarith
  have hΛ1 : 1 ≤ 1 + log p.B := by linarith [p.one_le_log_B]
  have hCb := Cb3_nonneg hn hγ hγ1
  rcases Nat.eq_zero_or_pos p.T with hT | hT
  · rw [hT]; push_cast; have := one_le_pow₀ (n := p.r - 1) hΛ1; positivity
  have hm0 : 0 < m := p.m_pos hT
  have hr1 := p.one_le_r hm0
  rcases (show p.r = 1 ∨ p.r = 2 by omega) with h1 | h2
  · rw [h1, Nat.sub_self, pow_zero, mul_one]
    exact (rank_one_expl hn hm hγ1 (by linarith [sq_nonneg γ]) (by norm_num) p h1 hB hρT hε).trans
      (Cph_le_Cb3 hn hγ hγ1)
  -- rank two: Steps 1, 4–9 with phases of length at most `1367 ℓ_γ/γ⁴`
  rw [h2, show 2 - 1 = 1 by norm_num, pow_one]
  set q := p.restrict hm0 with hq
  have hqB : q.B = p.B := rfl
  have hqT : q.T = p.T := rfl
  have hqρ : q.ρ = p.ρ := rfl
  have hqr : q.r = p.r := rfl
  have hρ0 := p.rho_nonneg
  have hρε : p.ρ ≤ eps3 n γ := le_trans (le_mul_of_one_le_right hρ0 hΛ1) hε
  have hρℓ : q.ρ * (Cph γ + 1) ≤ (γ / 2) ^ 2 / 64 := by
    rw [hqρ]; exact phase_window hγ hγ1 hρε
  have hsub : ∀ (m' : ℕ) (q' : AuxProcess E m' (γ / 2) (γ ^ 2 / 32 / 2) (2 * (17 * n / γ)) (1 + 1)),
      m' < m → q'.B = q.B → q'.ρ = q.ρ → q'.ρ * q'.T ≤ 1 / 2 → q'.r + 1 ≤ q.r →
      (q'.T : ℝ) ≤ Cph γ := by
    intro m' q' hm' hB' hρ' hT' hr'
    rcases Nat.eq_zero_or_pos q'.T with hT0 | hT0
    · rw [hT0]; push_cast; exact Cph_nonneg hγ hγ1
    have hr1' := q'.one_le_r (q'.m_pos hT0)
    rw [hqr, h2] at hr'
    refine rank_one_expl hn (by omega) hγ1 (by ring_nf; rfl) (by norm_num) q' (by omega)
      (by rw [hB', hqB]; exact hB) hT' (by rw [hB', hρ', hqB, hqρ]; exact hε)
  have hcore := q.T_le_core (by rw [hqρ, hqT]; exact hρT) (big_expl hn hm hγ1 q hB)
    (restrict_x_mem p _) (restrict_vstar_mem p _) (Cph_nonneg hγ hγ1) hρℓ hsub
  rw [hqT, hqB] at hcore
  exact hcore.trans (rank2_total hn hγ hγ1 p.B_ge (n0_le_expl hn hγ hγ1 p.B_ge)
    (Cph_nonneg hγ hγ1) le_rfl)

end AuxProcess

namespace Traj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- **Lemma 12 for rank `2 ≤ r ≤ 3`, explicitly.** With `C_b = 1.8·10⁵ (1 + ln n) ℓ_γ/γ⁶`,
`B ≥ 16384 n/γ⁴` and `ρ(1 + ln B) ≤ ε_*`, and the remaining hypotheses of Lemma 12,
`t_b - t_a ≤ N (ℓ_* + 1)`. -/
theorem lemma12_expl (hn : 1 ≤ n) (g : Traj E n) (hr2 : 2 ≤ g.r) (hr3 : g.r ≤ 3)
    (hB : Bexp n g.γ ≤ g.B) (hε : g.ρ * (1 + log g.B) ≤ eps3 n g.γ)
    (hρℓ : g.ρ * (Cb3 n g.γ * (1 + log g.B) ^ (g.r - 2)) ≤ g.γ ^ 2 / (272 * n))
    {T ta tb : ℕ} {A : ℝ} (h : g.L12 T ta tb A) :
    ((tb - ta : ℕ) : ℝ) ≤ (1 + 280 * n / g.γ ^ 2 * log (17 * g.η / (g.γ * A))) *
      (Cb3 n g.γ * (1 + log g.B) ^ (g.r - 2) + 1) := by
  have hγ := g.gamma_pos
  have hγ1 := g.gamma_le_one
  have hΛ1 : 1 ≤ 1 + log g.B := by have := h.one_le_log_B; linarith
  have hCb := Cb3_nonneg hn hγ hγ1
  refine g.blocks_core h (by have := one_le_pow₀ (n := g.r - 2) hΛ1; positivity) hρℓ ?_
  intro m' q hm' hqB hqρ hqT hqr
  have h1 := q.aux_expl hn hm'.le hγ1 (by omega) (by rw [hqB]; exact hB) hqT
    (by rw [hqB, hqρ]; exact hε)
  rw [hqB] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 ?_) hCb)
  omega

end Traj

end LogReg
