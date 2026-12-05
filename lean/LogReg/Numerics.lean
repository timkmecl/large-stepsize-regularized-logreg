/-
Elementary real inequalities used in Theorem 3.
-/
import Mathlib

open Real

namespace LogReg

/-- `λ ln(1/λ) ≤ 2√λ`. -/
lemma lam_log_le_two_sqrt {lam : ℝ} (hlam : 0 < lam) : lam * log (1 / lam) ≤ 2 * sqrt lam := by
  set u := sqrt lam with hu
  have hu0 : 0 < u := sqrt_pos.2 hlam
  have hul : u * u = lam := mul_self_sqrt hlam.le
  have hΛu : log (1 / lam) = 2 * log (1 / u) := by
    rw [← hul, show 1 / (u * u) = (1 / u) ^ 2 by ring, log_pow]; norm_num
  have hlog : log (1 / u) ≤ 1 / u := by
    have := log_le_sub_one_of_pos (by positivity : 0 < 1 / u); linarith
  rw [hΛu, ← hul]
  have : u * log (1 / u) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlog hu0.le
    rwa [mul_one_div_cancel hu0.ne'] at this
  nlinarith

/-- `ln 22 ≤ 3.1`. -/
lemma log_22_le : log 22 ≤ 3.1 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have e1 := exp_one_gt_d9
  have e2 : (1.1 : ℝ) ≤ exp 0.1 := by linarith [add_one_le_exp (0.1 : ℝ)]
  have e : exp 3.1 = exp 1 * exp 1 * exp 1 * exp 0.1 := by
    rw [← exp_add, ← exp_add, ← exp_add]; norm_num
  rw [e]
  have h1 : (2.718 : ℝ) * 2.718 ≤ exp 1 * exp 1 := mul_le_mul (by linarith) (by linarith)
    (by norm_num) (by positivity)
  have h2 : (2.718 : ℝ) * 2.718 * 2.718 ≤ exp 1 * exp 1 * exp 1 :=
    mul_le_mul h1 (by linarith) (by norm_num) (by positivity)
  have h3 : (2.718 : ℝ) * 2.718 * 2.718 * 1.1 ≤ exp 1 * exp 1 * exp 1 * exp 0.1 :=
    mul_le_mul h2 e2 (by norm_num) (by positivity)
  linarith

/-- `λ ln(1/λ)² ≤ γ⁴/1024` for `λ ≤ (γ⁴/512)²`. -/
lemma lam_log_sq_le {γ lam : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hlam : 0 < lam)
    (hl : lam ≤ (γ ^ 4 / 512) ^ 2) : lam * log (1 / lam) ^ 2 ≤ γ ^ 4 / 1024 := by
  have hγ4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hγ40 : 0 < γ ^ 4 := by positivity
  set y := sqrt (sqrt (1 / lam)) with hy
  have hy0 : 0 < y := sqrt_pos.2 (sqrt_pos.2 (by positivity))
  have hy2 : y ^ 2 = sqrt (1 / lam) := sq_sqrt (sqrt_nonneg _)
  have hy4 : y ^ 4 = 1 / lam := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, sq_sqrt (by positivity)]
  have hinv : (512 / γ ^ 4) ^ 2 ≤ 1 / lam := by
    rw [show (512 / γ ^ 4) ^ 2 = 1 / (γ ^ 4 / 512) ^ 2 by field_simp]
    exact one_div_le_one_div_of_le hlam hl
  have hy2b : 512 / γ ^ 4 ≤ y ^ 2 := by
    rw [hy2]
    calc 512 / γ ^ 4 = sqrt ((512 / γ ^ 4) ^ 2) := (sqrt_sq (by positivity)).symm
      _ ≤ sqrt (1 / lam) := sqrt_le_sqrt hinv
  have hy22 : 22 ≤ y := by
    have h512 : (512 : ℝ) ≤ 512 / γ ^ 4 := by rw [le_div_iff₀ hγ40]; nlinarith
    have : (22 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hy0.le (by norm_num)).1 this
  have hΛ : log (1 / lam) = 4 * log y := by
    rw [← hy4, log_pow]; norm_num
  have hlogy : log y ≤ 0.17 * y := by
    have h1 := log_le_sub_one_of_pos (by positivity : 0 < y / 22)
    have h2 : log y = log (y / 22) + log 22 := by
      rw [← log_mul (by positivity) (by norm_num)]; congr 1; field_simp
    have := log_22_le
    linarith
  have hlog0 : 0 ≤ log y := log_nonneg (by linarith)
  have hsq : 32 * log y ^ 2 ≤ y ^ 2 := by nlinarith
  have hlam_eq : lam = 1 / y ^ 4 := by rw [hy4]; field_simp
  rw [hΛ, hlam_eq, show 1 / y ^ 4 * (4 * log y) ^ 2 = 16 * log y ^ 2 / y ^ 4 by ring,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 512 * y ^ 2 ≤ γ ^ 4 * y ^ 4 := by
    have := mul_le_mul_of_nonneg_right hy2b (by positivity : (0 : ℝ) ≤ γ ^ 4 * y ^ 2)
    have e : 512 / γ ^ 4 * (γ ^ 4 * y ^ 2) = 512 * y ^ 2 := by field_simp
    nlinarith
  nlinarith

/-- `x/2 ≤ ln(1 + x)` for `0 ≤ x ≤ 1`. -/
lemma half_le_log_one_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have := log_le_sub_one_of_pos (by positivity : 0 < 1 / (1 + x))
  rw [one_div, log_inv] at this
  have e : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
  rw [e] at this
  have : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left h0 hpos (by linarith)
  linarith

/-- `(1 - ρ)^k ≤ e^{-ρ k}` for `ρ ≤ 1`. -/
lemma one_sub_pow_le_exp {ρ : ℝ} (h1 : ρ ≤ 1) (k : ℕ) : (1 - ρ) ^ k ≤ exp (-(ρ * k)) := by
  rw [show -(ρ * k) = k * (-ρ) by ring, exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-ρ)]) k

end LogReg
