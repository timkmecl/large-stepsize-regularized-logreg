/-
Proposition 13: the explicit constants for rank at most three, and the scalar inequalities
behind them.

* `ellg γ = ℓ_γ = ln(2010/γ⁴)`.
* `Cph γ = 1367 ℓ_γ/γ⁴`, the length of a phase (a rank-one process).
* `Cb3 n γ = 1.8·10⁵ (1 + ln n) ℓ_γ/γ⁶`, the constant `C_b` of Lemma 12 for `r ≤ 3`.
* `Bexp n γ = 16384 n/γ⁴`, the threshold on `B = η/n`.
* `eps3 n γ = min{γ⁴/(4096(1 + ln(64n/γ²))), γ⁶/(3.6·10⁵ ℓ_γ)}`, the threshold on
  `ρ(1 + ln B)` used in Lemma 11 (the first two rows of the table in Appendix A.3).
* `cs3 n γ = c♯₃ = γ⁸/(10⁸ n (1 + ln n) ℓ_γ)`, `Cs3 n γ = C♯₃ = 1.1·10⁸ n (1 + ln n) ℓ_γ/γ⁸`
  and `ηs3 n γ = η♯₃ = 16384 n²/γ⁴`, the constants of Proposition 13.
-/
import LogReg.Thm4Setup

open Real

namespace LogReg

open AuxProcess

/-- `ℓ_γ = ln(2010/γ⁴)`. -/
noncomputable def ellg (γ : ℝ) : ℝ := log (2010 / γ ^ 4)

/-- The bound `1367 ℓ_γ/γ⁴` on the length of a phase. -/
noncomputable def Cph (γ : ℝ) : ℝ := 1367 * ellg γ / γ ^ 4

/-- The block constant `C_b = 1.8·10⁵ (1 + ln n) ℓ_γ/γ⁶`. -/
noncomputable def Cb3 (n : ℕ) (γ : ℝ) : ℝ := 180000 * (1 + log n) * ellg γ / γ ^ 6

/-- The threshold `16384 n/γ⁴` on `B`. -/
noncomputable def Bexp (n : ℕ) (γ : ℝ) : ℝ := 16384 * n / γ ^ 4

/-- The threshold on `ρ(1 + ln B)` inside Lemma 11. -/
noncomputable def eps3 (n : ℕ) (γ : ℝ) : ℝ :=
  min (γ ^ 4 / (4096 * (1 + log (64 * n / γ ^ 2)))) (γ ^ 6 / (360000 * ellg γ))

/-- `c♯₃ = γ⁸/(10⁸ n (1 + ln n) ℓ_γ)`. -/
noncomputable def cs3 (n : ℕ) (γ : ℝ) : ℝ := γ ^ 8 / (100000000 * n * (1 + log n) * ellg γ)

/-- `C♯₃ = 1.1·10⁸ n (1 + ln n) ℓ_γ/γ⁸`. -/
noncomputable def Cs3 (n : ℕ) (γ : ℝ) : ℝ := 110000000 * n * (1 + log n) * ellg γ / γ ^ 8

/-- `η♯₃ = 16384 n²/γ⁴`. -/
noncomputable def ηs3 (n : ℕ) (γ : ℝ) : ℝ := 16384 * n ^ 2 / γ ^ 4

lemma exp_four_lt : exp 4 < 2010 := by
  have h := exp_one_lt_d9
  have h0 := exp_pos 1
  have e : exp (4 : ℝ) = exp 1 ^ 4 := by rw [← exp_natCast_mul]; norm_num
  rw [e]
  have h2 : exp 1 ^ 2 < 7.39 := by nlinarith
  have h4 : exp 1 ^ 4 = (exp 1 ^ 2) ^ 2 := by ring
  rw [h4]
  nlinarith [sq_nonneg (exp 1)]

section

variable {γ : ℝ}

lemma ellg_ge (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 4 ≤ ellg γ := by
  unfold ellg
  have h4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hpos : 0 < γ ^ 4 := by positivity
  rw [le_log_iff_exp_le (by positivity)]
  have : (2010 : ℝ) ≤ 2010 / γ ^ 4 := by rw [le_div_iff₀ hpos]; nlinarith
  linarith [exp_four_lt]

lemma ellg_le_div (hγ : 0 < γ) (hγ1 : γ ≤ 1) : ellg γ ≤ ellg γ / γ ^ 4 := by
  have h4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hℓ := ellg_ge hγ hγ1
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **Phase length.** For `μ = γ/2` and `c ≥ γ²/64`, the rank-one constant
`2 + 8 ln⁺(2C₀/c)/(3θc)` of Lemma 11 is at most `1367 ℓ_γ/γ⁴`. -/
lemma Crank1_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) {cl : ℝ} (hcl : γ ^ 2 / 64 ≤ cl) :
    Crank1 (γ / 2) cl ≤ Cph γ := by
  have hcl0 : 0 < cl := lt_of_lt_of_le (by positivity) hcl
  have he := exp_one_gt_d9
  have he0 := exp_pos 1
  have hℓ := ellg_ge hγ hγ1
  have harg : 2 * (16 / (3 * exp 1 * ((γ / 2) ^ 2 / 2))) / cl ≤ 2010 / γ ^ 4 := by
    have e : 2 * (16 / (3 * exp 1 * ((γ / 2) ^ 2 / 2))) / cl =
        256 / (3 * exp 1 * γ ^ 2 * cl) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : γ ^ 4 ≤ 64 * (γ ^ 2 * cl) := by
      have := mul_le_mul_of_nonneg_left hcl (sq_nonneg γ)
      nlinarith
    have hp : 0 ≤ (exp 1 - 2.7182818283) * (γ ^ 2 * cl) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  unfold Crank1 Cph
  set X := max 0 (log (2 * (16 / (3 * exp 1 * ((γ / 2) ^ 2 / 2))) / cl)) with hXdef
  have hX : X ≤ ellg γ := max_le (by linarith) (log_le_log (by positivity) harg)
  have hθ : 0 < 3 * ((γ / 2) ^ 2 / 2) * cl := by positivity
  have h1 : 8 * X / (3 * ((γ / 2) ^ 2 / 2) * cl) ≤
      8 * ellg γ / (3 * ((γ / 2) ^ 2 / 2) * (γ ^ 2 / 64)) := by
    calc 8 * X / (3 * ((γ / 2) ^ 2 / 2) * cl) ≤ 8 * ellg γ / (3 * ((γ / 2) ^ 2 / 2) * cl) :=
          div_le_div_of_nonneg_right (by linarith) hθ.le
      _ ≤ 8 * ellg γ / (3 * ((γ / 2) ^ 2 / 2) * (γ ^ 2 / 64)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hcl (by positivity))
  have e2 : 8 * ellg γ / (3 * ((γ / 2) ^ 2 / 2) * (γ ^ 2 / 64)) =
      4096 / 3 * (ellg γ / γ ^ 4) := by
    field_simp; ring
  have h3 := ellg_le_div hγ hγ1
  have e3 : 1367 * ellg γ / γ ^ 4 = 1367 * (ellg γ / γ ^ 4) := by ring
  rw [e3]
  linarith

lemma Cph_nonneg (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 0 ≤ Cph γ := by
  have := ellg_ge hγ hγ1
  unfold Cph; positivity

lemma Cb3_nonneg {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 0 ≤ Cb3 n γ := by
  have := ellg_ge hγ hγ1
  have : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  unfold Cb3; positivity

lemma Cph_le_Cb3 {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) : Cph γ ≤ Cb3 n γ := by
  have hℓ := ellg_ge hγ hγ1
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  have h64 : γ ^ 6 ≤ γ ^ 4 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
  unfold Cph Cb3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 1367 * ellg γ * γ ^ 6 ≤ 1367 * ellg γ * γ ^ 4 :=
    mul_le_mul_of_nonneg_left h64 (by positivity)
  have h2 : 0 ≤ (180000 * (1 + log n) - 1367) * ellg γ * γ ^ 4 := by
    have : 0 ≤ 180000 * (1 + log (n : ℝ)) - 1367 := by linarith
    positivity
  nlinarith

/-- **Number of phases.** `n₀ ≤ 130 (1 + ln n)(1 + ln B)/γ²` for `μ = γ/2`, `Q = 17n/γ`. -/
lemma n0_le_expl {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {B : ℝ} (hB : exp 1 ≤ B) :
    (n0 (γ / 2) (17 * n / γ) B : ℝ) ≤ 130 * (1 + log n) * (1 + log B) / γ ^ 2 := by
  have hB0 : 0 < B := lt_of_lt_of_le (exp_pos 1) hB
  have hlog : 1 ≤ log B := by rw [le_log_iff_exp_le hB0]; exact hB
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hn'
  unfold n0
  push_cast
  set L := log (1 + (γ / 2) ^ 2 / 16) with hLdef
  have hx1 : (γ / 2) ^ 2 / 16 ≤ 1 := by nlinarith
  have hL : γ ^ 2 / 128 ≤ L := by
    have := half_le_log_one_add (by positivity) hx1
    have e : (γ / 2) ^ 2 / 16 / 2 = γ ^ 2 / 128 := by ring
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set X := max 0 (log (17 * n / γ * B / (16 / (γ / 2) * log B))) with hXdef
  have hX0 : 0 ≤ X := le_max_left _ _
  have hX : X ≤ log n + log B := by
    apply max_le (by linarith)
    have harg : 17 * n / γ * B / (16 / (γ / 2) * log B) ≤ n * B := by
      have e : 17 * n / γ * B / (16 / (γ / 2) * log B) = 17 * (n * B) / (32 * log B) := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      have : 0 ≤ (n : ℝ) * B := by positivity
      nlinarith
    calc log (17 * n / γ * B / (16 / (γ / 2) * log B)) ≤ log (n * B) :=
          log_le_log (by positivity) harg
      _ = log n + log B := log_mul (by positivity) hB0.ne'
  have hceil : (⌈X / L⌉₊ : ℝ) < X / L + 1 := Nat.ceil_lt_add_one (div_nonneg hX0 hLpos.le)
  have hdiv : X / L ≤ 128 * (log n + log B) / γ ^ 2 := by
    calc X / L ≤ (log n + log B) / L := div_le_div_of_nonneg_right hX hLpos.le
      _ ≤ (log n + log B) / (γ ^ 2 / 128) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL
      _ = 128 * (log n + log B) / γ ^ 2 := by field_simp
  have hprod : log n + log B + 1 ≤ (1 + log n) * (1 + log B) := by nlinarith
  have hP1 : 1 ≤ (1 + log (n : ℝ)) * (1 + log B) := by nlinarith
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have key : 128 * (log n + log B) + 2 * γ ^ 2 ≤ 130 * (1 + log n) * (1 + log B) := by nlinarith
  have e1 : 128 * (log n + log B) / γ ^ 2 + 2 = (128 * (log n + log B) + 2 * γ ^ 2) / γ ^ 2 := by
    field_simp
  have h2 : 128 * (log n + log B) / γ ^ 2 + 2 ≤ 130 * (1 + log n) * (1 + log B) / γ ^ 2 := by
    rw [e1]; exact div_le_div_of_nonneg_right key (by positivity)
  linarith

/-- **Block length in rank two.** `64 ln B/(μ²c) + 1 + N ℓ ≤ C_b (1 + ln B)` for the block
parameters, `N ≤ 130 (1 + ln n)(1 + ln B)/γ²` phases and phases of length
`ℓ ≤ 1367 ℓ_γ/γ⁴`. -/
lemma rank2_total {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {B N ℓ : ℝ}
    (hB : exp 1 ≤ B) (hN : N ≤ 130 * (1 + log n) * (1 + log B) / γ ^ 2) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ Cph γ) :
    64 * log B / ((γ / 2) ^ 2 * (γ ^ 2 / 32)) + 1 + N * ℓ ≤ Cb3 n γ * (1 + log B) := by
  have hB0 : 0 < B := lt_of_lt_of_le (exp_pos 1) hB
  have hlog : 1 ≤ log B := by rw [le_log_iff_exp_le hB0]; exact hB
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hn'
  have hℓg := ellg_ge hγ hγ1
  set u := 1 / γ ^ 2 with hu
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]; nlinarith
  set a := 1 + log (n : ℝ) with ha
  set Λ := 1 + log B with hΛ
  have ha1 : 1 ≤ a := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have e1 : 64 * log B / ((γ / 2) ^ 2 * (γ ^ 2 / 32)) = 8192 * u ^ 2 * log B := by
    rw [hu]; field_simp; ring
  have eN : 130 * a * Λ / γ ^ 2 = 130 * a * Λ * u := by rw [hu]; field_simp
  have eℓ : Cph γ = 1367 * ellg γ * u ^ 2 := by unfold Cph; rw [hu]; field_simp
  have eC : Cb3 n γ = 180000 * a * ellg γ * u ^ 3 := by unfold Cb3; rw [hu, ha]; field_simp
  rw [e1, eC]
  rw [eN] at hN
  rw [eℓ] at hℓ
  have hN0 : 0 ≤ N ∨ N < 0 := le_or_gt 0 N
  have hNℓ : N * ℓ ≤ 177710 * a * ellg γ * u ^ 3 * Λ := by
    rcases hN0 with hN0 | hN0
    · calc N * ℓ ≤ (130 * a * Λ * u) * (1367 * ellg γ * u ^ 2) :=
            mul_le_mul hN hℓ hℓ0 (by positivity)
        _ = 177710 * a * ellg γ * u ^ 3 * Λ := by ring
    · have : N * ℓ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hN0.le hℓ0
      have : 0 ≤ 177710 * a * ellg γ * u ^ 3 * Λ := by positivity
      linarith
  have hu23 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have h1 : 8192 * u ^ 2 * log B + 1 ≤ 8193 * u ^ 3 * Λ := by
    have : 8192 * u ^ 2 * log B + 1 ≤ 8193 * u ^ 2 * Λ := by nlinarith
    have : u ^ 2 * Λ ≤ u ^ 3 * Λ := mul_le_mul_of_nonneg_right hu23 (by linarith)
    linarith
  have h2 : 8193 * u ^ 3 * Λ ≤ 2290 * a * ellg γ * u ^ 3 * Λ := by
    have hp : 0 ≤ u ^ 3 * Λ := by positivity
    have : (8193 : ℝ) ≤ 2290 * a * ellg γ := by nlinarith
    have := mul_le_mul_of_nonneg_right this hp
    linarith [show 2290 * a * ellg γ * (u ^ 3 * Λ) = 2290 * a * ellg γ * u ^ 3 * Λ by ring,
      show (8193 : ℝ) * (u ^ 3 * Λ) = 8193 * u ^ 3 * Λ by ring]
  have e3 : 180000 * a * ellg γ * u ^ 3 * Λ =
      177710 * a * ellg γ * u ^ 3 * Λ + 2290 * a * ellg γ * u ^ 3 * Λ := by ring
  linarith

/-- `ε_* ≤ μ²c/(16(1 + ln⁺(m/c)))` for `m ≤ n`, `μ = γ/2`, `c ≥ γ²/64`. -/
lemma eps3_le_epsRank1 {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {cl : ℝ} (hcl : γ ^ 2 / 64 ≤ cl) : eps3 n γ ≤ epsRank1 m (γ / 2) cl := by
  have hcl0 : 0 < cl := lt_of_lt_of_le (by positivity) hcl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hY1 : 1 ≤ 64 * (n : ℝ) / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hY0 : 0 ≤ log (64 * (n : ℝ) / γ ^ 2) := log_nonneg hY1
  have hmax : max 0 (log (m / cl)) ≤ log (64 * n / γ ^ 2) := by
    apply max_le hY0
    have hx : (m : ℝ) / cl ≤ 64 * n / γ ^ 2 := by
      rw [div_le_div_iff₀ hcl0 (by positivity)]
      have := mul_le_mul_of_nonneg_left hcl (by positivity : (0 : ℝ) ≤ 64 * n)
      have : (m : ℝ) * γ ^ 2 ≤ n * γ ^ 2 := mul_le_mul_of_nonneg_right hm' (by positivity)
      nlinarith
    rcases (div_nonneg (Nat.cast_nonneg m) hcl0.le : (0 : ℝ) ≤ m / cl).eq_or_lt with h | h
    · rw [← h, log_zero]; exact hY0
    · exact log_le_log h hx
  refine (min_le_left _ _).trans ?_
  unfold epsRank1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  set D := 1 + max 0 (log (m / cl)) with hD
  set D' := 1 + log (64 * (n : ℝ) / γ ^ 2) with hD'
  have hD1 : 1 ≤ D := by linarith [le_max_left 0 (log (m / cl))]
  have hDD : D ≤ D' := by linarith
  have h1 : γ ^ 4 / 256 ≤ (γ / 2) ^ 2 * cl := by
    have := mul_le_mul_of_nonneg_left hcl (by positivity : (0 : ℝ) ≤ γ ^ 2)
    nlinarith
  have h2 : γ ^ 4 * (16 * D) ≤ γ ^ 4 / 256 * (4096 * D') := by
    have : 0 ≤ γ ^ 4 := by positivity
    nlinarith
  have h3 : γ ^ 4 / 256 * (4096 * D') ≤ (γ / 2) ^ 2 * cl * (4096 * D') :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

/-- **Phase window.** `ρ ≤ ε_*` gives `ρ (ℓ_ph + 1) ≤ δ_μ = μ²/64`. -/
lemma phase_window {n : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {ρ : ℝ}
    (hε : ρ ≤ eps3 n γ) : ρ * (Cph γ + 1) ≤ (γ / 2) ^ 2 / 64 := by
  have hℓ := ellg_ge hγ hγ1
  have hε' : ρ ≤ γ ^ 6 / (360000 * ellg γ) := hε.trans (min_le_right _ _)
  have h1 : Cph γ + 1 ≤ 1368 * ellg γ / γ ^ 4 := by
    have h := ellg_le_div hγ hγ1
    have e : 1368 * ellg γ / γ ^ 4 = 1367 * ellg γ / γ ^ 4 + ellg γ / γ ^ 4 := by ring
    unfold Cph; linarith
  have h2 : ρ * (Cph γ + 1) ≤ γ ^ 6 / (360000 * ellg γ) * (1368 * ellg γ / γ ^ 4) :=
    mul_le_mul hε' h1 (by linarith [Cph_nonneg hγ hγ1]) (by positivity)
  have e : γ ^ 6 / (360000 * ellg γ) * (1368 * ellg γ / γ ^ 4) = 1368 / 360000 * γ ^ 2 := by
    field_simp
  have e2 : (γ / 2) ^ 2 / 64 = 1 / 256 * γ ^ 2 := by ring
  rw [e2]
  nlinarith [sq_nonneg γ]

lemma eps3_pos {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 0 < eps3 n γ := by
  have hℓ := ellg_ge hγ hγ1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hY1 : 1 ≤ 64 * (n : ℝ) / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have := log_nonneg hY1
  unfold eps3
  exact lt_min (by positivity) (by positivity)

/-! ### The constants of Theorem 4 -/

lemma Cb3_add_one_le {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Cb3 n γ + 1 ≤ 181000 * (1 + log n) * ellg γ / γ ^ 6 := by
  have hℓ := ellg_ge hγ hγ1
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  have h6 : γ ^ 6 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have h : 1 ≤ 1000 * (1 + log n) * ellg γ / γ ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    have : (4 : ℝ) ≤ (1 + log n) * ellg γ := by nlinarith
    nlinarith
  have e : 181000 * (1 + log n) * ellg γ / γ ^ 6 =
      180000 * (1 + log n) * ellg γ / γ ^ 6 + 1000 * (1 + log n) * ellg γ / γ ^ 6 := by ring
  unfold Cb3; linarith

lemma cs3_pos {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 0 < cs3 n γ := by
  have hℓ := ellg_ge hγ hγ1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hn'
  unfold cs3; positivity

/-- `c♯₃ ≤ γ⁸/10⁸`. -/
lemma cs3_le_base {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    cs3 n γ ≤ γ ^ 8 / (100000000 * n * (1 + log n)) := by
  have hℓ := ellg_ge hγ hγ1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hn'
  unfold cs3
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : 0 ≤ 100000000 * (n : ℝ) * (1 + log n) := by positivity
  nlinarith

lemma cs3_le_4096 {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    cs3 n γ ≤ γ ^ 4 / 4096 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hn'
  refine (cs3_le_base hn hγ hγ1).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h84 : γ ^ 8 ≤ γ ^ 4 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
  have h1 : (1 : ℝ) ≤ n * (1 + log n) := by nlinarith
  have : 0 ≤ γ ^ 4 := by positivity
  nlinarith

lemma cs3_le_c0 {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) : cs3 n γ ≤ c0 γ := by
  refine (cs3_le_4096 hn hγ hγ1).trans ?_
  unfold c0
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

/-- `c♯₃ ≤ ε_*/2`. -/
lemma cs3_le_eps {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    cs3 n γ ≤ eps3 n γ / 2 := by
  have hℓ := ellg_ge hγ hγ1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hn'
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have h84 : γ ^ 8 ≤ γ ^ 4 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
  have h86 : γ ^ 8 ≤ γ ^ 6 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
  have hY1 : 1 ≤ 64 * (n : ℝ) / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hY0 := log_nonneg hY1
  -- `1 + ln(64n/γ²) ≤ 1 + ln n + ℓ_γ ≤ 2 (1 + ln n) ℓ_γ`
  have hY : log (64 * (n : ℝ) / γ ^ 2) ≤ log n + ellg γ := by
    unfold ellg
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have e : (n : ℝ) * (2010 / γ ^ 4) * γ ^ 2 = 2010 * n / γ ^ 2 := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have : 0 < (n : ℝ) := by linarith
    nlinarith
  have hY2 : 1 + log (64 * (n : ℝ) / γ ^ 2) ≤ 2 * ((1 + log n) * ellg γ) := by nlinarith
  unfold eps3
  rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 2), le_min_iff]
  constructor
  · unfold cs3
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : γ ^ 8 * (4096 * (1 + log (64 * n / γ ^ 2)) * 2) ≤
        γ ^ 8 * (16384 * ((1 + log n) * ellg γ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    have h2 : γ ^ 8 * (16384 * ((1 + log n) * ellg γ)) ≤
        γ ^ 4 * (100000000 * n * (1 + log n) * ellg γ) := by
      have hp : 0 ≤ (1 + log (n : ℝ)) * ellg γ := by positivity
      have : 16384 * ((1 + log (n : ℝ)) * ellg γ) ≤ 100000000 * n * (1 + log n) * ellg γ := by
        nlinarith
      calc γ ^ 8 * (16384 * ((1 + log n) * ellg γ)) ≤ γ ^ 4 * (16384 * ((1 + log n) * ellg γ)) :=
            mul_le_mul_of_nonneg_right h84 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  · unfold cs3
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : 0 ≤ ellg γ := by linarith
    have : 360000 * ellg γ * 2 ≤ 100000000 * n * (1 + log n) * ellg γ := by
      have : (1 : ℝ) ≤ n * (1 + log n) := by nlinarith
      nlinarith
    calc γ ^ 8 * (360000 * ellg γ * 2) ≤ γ ^ 6 * (360000 * ellg γ * 2) :=
          mul_le_mul_of_nonneg_right h86 (by positivity)
      _ ≤ γ ^ 6 * (100000000 * n * (1 + log n) * ellg γ) :=
          mul_le_mul_of_nonneg_left this (by positivity)

/-- `c♯₃ ≤ γ²/(272 n · 2 (C_b + 1))`. -/
lemma cs3_le_block {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    cs3 n γ ≤ γ ^ 2 / (272 * n * 2 * (Cb3 n γ + 1)) := by
  have hℓ := ellg_ge hγ hγ1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hn'
  have hC := Cb3_add_one_le hn hγ hγ1
  have hC0 : 0 < Cb3 n γ + 1 := by linarith [Cb3_nonneg hn hγ hγ1]
  have h1 : γ ^ 2 / (272 * n * 2 * (181000 * (1 + log n) * ellg γ / γ ^ 6)) ≤
      γ ^ 2 / (272 * n * 2 * (Cb3 n γ + 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hC (by positivity))
  refine le_trans ?_ h1
  have e : γ ^ 2 / (272 * n * 2 * (181000 * (1 + log n) * ellg γ / γ ^ 6)) =
      γ ^ 8 / (98464000 * n * (1 + log n) * ellg γ) := by
    field_simp; ring
  rw [e]
  unfold cs3
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : 0 ≤ (n : ℝ) * (1 + log n) * ellg γ := by positivity
  nlinarith

/-- `562 n (C_b + 1)/γ² ≤ C♯₃`. -/
lemma Cs_le_Cs3 {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    562 * n * (Cb3 n γ + 1) / γ ^ 2 ≤ Cs3 n γ := by
  have hℓ := ellg_ge hγ hγ1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg hn'
  have hC := Cb3_add_one_le hn hγ hγ1
  have h1 : 562 * n * (Cb3 n γ + 1) / γ ^ 2 ≤
      562 * n * (181000 * (1 + log n) * ellg γ / γ ^ 6) / γ ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity)
  refine h1.trans ?_
  have e : 562 * n * (181000 * (1 + log n) * ellg γ / γ ^ 6) / γ ^ 2 =
      101722000 * n * (1 + log n) * ellg γ / γ ^ 8 := by
    field_simp; ring
  rw [e]
  unfold Cs3
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : 0 ≤ (n : ℝ) * (1 + log n) * ellg γ := by positivity
  nlinarith

lemma Cs3_nonneg {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 0 ≤ Cs3 n γ := by
  have hℓ := ellg_ge hγ hγ1
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  unfold Cs3; positivity

/-! ### The threshold `η♯₃` -/

lemma n_le_ηs3 {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) : (n : ℝ) ≤ ηs3 n γ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  unfold ηs3
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma le_ηs3 {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 256 / γ ^ 2 ≤ ηs3 n γ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  unfold ηs3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 : ℝ) ≤ n ^ 2 := by nlinarith
  have e : 256 * γ ^ 4 = 256 * γ ^ 2 * γ ^ 2 := by ring
  rw [e]
  have h1 : 256 * γ ^ 2 * γ ^ 2 ≤ 256 * γ ^ 2 := by nlinarith [sq_nonneg γ]
  nlinarith [sq_nonneg γ]

/-- The thresholds on `B = η/n` from `η ≥ η♯₃`. -/
lemma B_facts3 {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {η : ℝ} (hη : ηs3 n γ ≤ η) :
    Bexp n γ ≤ η / n ∧ (n : ℝ) ≤ η / n ∧ exp 1 ≤ η / n ∧ 1 / (η / n) ^ 6 ≤ γ ^ 2 / 32 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hB : Bexp n γ ≤ η / n := by
    unfold Bexp; unfold ηs3 at hη
    rw [le_div_iff₀ hn0]
    have e : 16384 * (n : ℝ) / γ ^ 4 * n = 16384 * n ^ 2 / γ ^ 4 := by ring
    linarith
  have hBn : (n : ℝ) ≤ Bexp n γ := by
    unfold Bexp; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hB16 : 16384 ≤ Bexp n γ := by
    unfold Bexp; rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hB, hBn.trans hB, by linarith [exp_one_lt_d9], ?_⟩
  set B := η / n
  have hB1 : 1 ≤ B := by linarith
  have h6 : B ≤ B ^ 6 := le_self_pow₀ hB1 (by norm_num)
  have hγB : 32 / γ ^ 2 ≤ B := by
    have : 32 / γ ^ 2 ≤ Bexp n γ := by
      unfold Bexp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e : 32 * γ ^ 4 = 32 * γ ^ 2 * γ ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg γ]
    linarith
  calc 1 / B ^ 6 ≤ 1 / B := one_div_le_one_div_of_le (by positivity) h6
    _ ≤ 1 / (32 / γ ^ 2) := one_div_le_one_div_of_le (by positivity) hγB
    _ = γ ^ 2 / 32 := by field_simp

/-- `λ₁ = γ⁴/(288 n (η♯₃)²) ≥ γ¹²/(8·10¹⁰ n⁵)`. -/
lemma lam1_ge {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) :
    γ ^ 12 / (80000000000 * n ^ 5) ≤ γ ^ 4 / (288 * n * ηs3 n γ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : γ ^ 4 / (288 * n * ηs3 n γ ^ 2) = γ ^ 12 / (77309411328 * n ^ 5) := by
    unfold ηs3; field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : (0 : ℝ) ≤ n ^ 5 := by positivity
  nlinarith

end

end LogReg
