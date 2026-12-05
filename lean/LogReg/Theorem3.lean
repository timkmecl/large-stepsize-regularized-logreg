/-
Theorem 3 of the paper (polylogarithmic iteration complexity in two dimensions), with an
explicit constant: `T(ε) = 2000 γ⁻⁴ Λ (Λ + ln(1/ε))`.
-/
import LogReg.Theorem2
import LogReg.EntryTime
import LogReg.Numerics

open Real Set Finset Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {z : Fin n → E}

/-- From `w₀ = 0`, `‖w_t‖ ≤ η/ρ = 1/λ` for all `t` (proof of Theorem 3, Phase B). -/
lemma norm_le_of_zero (hd : ∀ i, ‖z i‖ ≤ 1) (hn : 0 < n) {η lam : ℝ} (hη : 0 < η)
    (hlam : 0 < lam) (hρ1 : η * lam ≤ 1) (w : ℕ → E)
    (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (hw0 : w 0 = 0) (t : ℕ) :
    ‖w t‖ ≤ 1 / lam := by
  induction t with
  | zero => rw [hw0, norm_zero]; positivity
  | succ t ih =>
    rw [hw, gdStep_eq]
    have hv : ‖v z η (w t)‖ ≤ η :=
      (norm_v_le hd hη.le (w t)).trans (P_lt hn hη (w t)).le
    calc ‖(1 - η * lam) • w t + v z η (w t)‖ ≤ ‖(1 - η * lam) • w t‖ + ‖v z η (w t)‖ :=
          norm_add_le _ _
      _ = (1 - η * lam) * ‖w t‖ + ‖v z η (w t)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ (1 - η * lam) * (1 / lam) + η :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) hv
      _ = 1 / lam := by field_simp; ring

lemma ell_le_log_two {m : ℝ} (hm : 0 ≤ m) : ell m ≤ log 2 := by
  unfold ell
  apply log_le_log (by positivity)
  have : exp (-m) ≤ 1 := exp_le_one_iff.2 (by linarith)
  linarith

lemma Fstar_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ Fstar z lam := by
  unfold Fstar
  exact le_ciInf fun y => F_nonneg hlam y

/-- **Theorem 3, Phase B.** If GD enters `{P ≤ θ₀}` at time `τ` (from `w₀ = 0`), then
`F(w_{τ+k}) - F* ≤ ε` as soon as `ρ k ≥ ln(1/λ) + ln(1/ε)`. -/
lemma phaseB {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁) {η lam : ℝ}
    (hlam : 0 < lam) (hlsmall : lam ≤ 1 / 32) (hη : 0 < η) (hη1 : 1 ≤ η) (hρ1 : η * lam ≤ 1)
    (hK1 : η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)))
    (hK2 : η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16)
    (hK4 : η * lam * log (16 / γ ^ 2) ≤ log 2)
    (w : ℕ → E2) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (hw0 : w 0 = 0)
    (τ : ℕ) (hτ : P z η (w τ) ≤ theta0 γ η n) {ε : ℝ} (hε0 : 0 < ε) (k : ℕ)
    (hρk : log (1 / lam) + log (1 / ε) ≤ η * lam * k) :
    F z lam (w (τ + k)) - Fstar z lam ≤ ε := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  set θ := theta0 γ η n with hθdef
  set Λ := log (1 / lam) with hΛ
  set ρ := η * lam with hρdef
  have hρ0 : 0 < ρ := mul_pos hη hlam
  -- Phase B: linear convergence from τ
  obtain ⟨-, -, hrate, -⟩ := lemma6_trajectory hd hη1 hlam hK1 hK2 hK4 w hw τ hτ
  set e : ℕ → ℝ := fun s => F z lam (w s) - Fstar z lam with he
  have hek : ∀ k, e (τ + k) ≤ (1 - ρ) ^ k * e τ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hrate (τ + k) (Nat.le_add_right _ _)
      have h2 : (1 - ρ) * e (τ + k) ≤ (1 - ρ) * ((1 - ρ) ^ k * e τ) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      simp only [he] at *
      rw [show τ + (k + 1) = τ + k + 1 by ring, pow_succ]
      linarith
  -- the gap at entry is at most 1/λ
  have heτ : e τ ≤ 1 / lam := by
    have hst : StableHyp z γ e₁ η lam (η * lam * log (1 / lam)) θ :=
      ⟨hd, hη1, hlam.le, rfl, hK1, hK2, hK4⟩
    have hL : 1 / n * ∑ k, ell ⟪z k, w τ⟫ ≤ 1 := by
      have : ∑ k, ell ⟪z k, w τ⟫ ≤ ∑ _k : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => (ell_le_log_two (hst.margin_pos hτ k).le).trans
          (by linarith [log_two_lt_d9])
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      rw [div_mul_eq_mul_div, one_mul, div_le_one hn]; exact this
    have hw' := norm_le_of_zero hd.norm_le hd.n_pos hη hlam hρ1 w hw hw0 τ
    have hR : lam / 2 * ‖w τ‖ ^ 2 ≤ 1 / (2 * lam) := by
      have : ‖w τ‖ ^ 2 ≤ (1 / lam) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw' 2
      calc lam / 2 * ‖w τ‖ ^ 2 ≤ lam / 2 * (1 / lam) ^ 2 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / (2 * lam) := by field_simp
    have hF0 := Fstar_nonneg (z := z) hlam.le
    have : 1 + 1 / (2 * lam) ≤ 1 / lam := by
      have e : 1 / lam = 1 / (2 * lam) + 1 / (2 * lam) := by field_simp; ring
      have : 1 ≤ 1 / (2 * lam) := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    simp only [he]; unfold F
    linarith
  have hexp : exp (-(ρ * k)) ≤ lam * ε := by
    calc exp (-(ρ * k)) ≤ exp (-(Λ + log (1 / ε))) := exp_le_exp.2 (by linarith)
      _ = lam * ε := by
          rw [hΛ, exp_neg, exp_add, exp_log (by positivity), exp_log (by positivity)]
          field_simp
  have heτ0 : 0 ≤ e τ := by simp only [he]; linarith [Fstar_le (z := z) hlam.le (w τ)]
  calc e (τ + k) ≤ (1 - ρ) ^ k * e τ := hek k
    _ ≤ exp (-(ρ * k)) * (1 / lam) :=
        mul_le_mul (one_sub_pow_le_exp hρ1 k) heτ (by positivity) (by positivity)
    _ ≤ lam * ε * (1 / lam) := mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = ε := by field_simp


/-- **Theorem 3 (Polylogarithmic iteration complexity).** Let the data in `ℝ²` satisfy
Assumption 1, let `0 < λ ≤ λ₀` with `ln(1/λ) ≥ γ² K_*/64`, and let `w₀ = 0` and
`η = c₀ / (λ ln(1/λ))`. Then for every `ε ∈ (0, 1]`, `F(w_t) - F* ≤ ε` for all
`t ≥ 2000 γ⁻⁴ Λ (Λ + ln(1/ε))`, where `Λ = ln(1/λ)`. -/
theorem theorem3 {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁) {lam : ℝ}
    (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hΛK : γ ^ 2 * Kstar γ n / 64 ≤ log (1 / lam))
    {η : ℝ} (hηdef : η = c0 γ / (lam * log (1 / lam)))
    (w : ℕ → E2) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (hw0 : w 0 = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : ℕ)
    (ht : 2000 / γ ^ 4 * log (1 / lam) * (log (1 / lam) + log (1 / ε)) ≤ t) :
    F z lam (w t) - Fstar z lam ≤ ε := by
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hγ4 : γ ^ 4 ≤ 1 := by nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hd.n_pos
  have hlA : lam ≤ γ ^ 2 / (32 * n) := hlam0.trans (min_le_left _ _)
  have hlB : lam ≤ (γ ^ 4 / (512 * n)) ^ 2 := hlam0.trans (min_le_right _ _)
  have hlB' : lam ≤ (γ ^ 4 / 512) ^ 2 := by
    refine hlB.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hlsmall : lam ≤ 1 / 32 := by
    have : γ ^ 2 / (32 * n) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  set Λ := log (1 / lam) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, le_log_iff_exp_le (by positivity)]
    have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    linarith [exp_one_lt_d9]
  have hΛ0 : 0 < Λ := by linarith
  have hKs : 3 ≤ Kstar γ n := by
    unfold Kstar
    have : 0 ≤ log (2 * n) := log_nonneg (by linarith)
    have : 0 ≤ 4 * (n : ℝ) / γ ^ 2 := by positivity
    have : 0 ≤ 32 * (1 + log (2 * n)) / γ ^ 4 := by positivity
    linarith
  have hKΛ : Kstar γ n ≤ 64 * Λ / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  -- the stepsize
  set ρ := η * lam with hρdef
  have hρ : ρ = γ ^ 4 / (256 * Λ) := by
    rw [hρdef, hηdef, c0]; field_simp
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hη : 0 < η := by rw [hηdef, c0]; positivity
  have hclam : clam γ n lam = c0 γ := by
    unfold clam
    apply min_eq_left
    rw [c0, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hΛK (sq_nonneg γ)
    calc γ ^ 4 / 256 * (4 * Kstar γ n) = γ ^ 2 * (γ ^ 2 * Kstar γ n / 64) := by ring
      _ ≤ γ ^ 2 * Λ := h1
  have hηmax : η ≤ clam γ n lam / (lam * log (1 / lam)) := by rw [hclam, hηdef]
  -- η ≥ n
  have hnη : (n : ℝ) ≤ η := by
    have h1 := lam_log_le_two_sqrt hlam
    have h2 : sqrt lam ≤ γ ^ 4 / (512 * n) := by
      calc sqrt lam ≤ sqrt ((γ ^ 4 / (512 * n)) ^ 2) := sqrt_le_sqrt hlB
        _ = γ ^ 4 / (512 * n) := sqrt_sq (by positivity)
    have h3 : lam * Λ ≤ γ ^ 4 / (256 * n) := by
      have : 2 * (γ ^ 4 / (512 * n)) = γ ^ 4 / (256 * n) := by field_simp; ring
      linarith
    rw [hηdef, c0, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h3 hn.le
    have e : (n : ℝ) * (γ ^ 4 / (256 * n)) = γ ^ 4 / 256 := by field_simp
    linarith
  have hη1 : 1 ≤ η := hn1.trans hnη
  -- (K1)–(K4) and the wedge hypotheses
  obtain ⟨hρ1, hK1, hK2, hK4, hK3⟩ := standing hd hlam hlam0 hη hηmax
  have h := wedgeHyp_of_paper hd hnη hlam hlam0 hK1 hK2 (hK3 hnη)
  set θ := theta0 γ η n with hθdef
  have hθ : θ = γ ^ 2 / 16 := h.theta_eq
  have hA : h.A = 8 * Λ / γ := by
    unfold WedgeHyp.A
    rw [hθ, ← hρdef, hρ]; field_simp; ring
  -- Lemma 8 (large stepsizes): `2 ln(η/θ₀) ≤ η`
  have hlog : 2 * log (η / θ) ≤ η := by
    have h1 : log (η / θ) ≤ 2 * Λ := by
      have := h.Kd
      rw [← hρdef] at this
      have e : γ ^ 2 * θ / 8 = ρ * (2 * Λ) := by rw [hθ, hρ]; field_simp; ring
      rw [e] at this
      exact le_of_mul_le_mul_left this hρ0
    have h2 := lam_log_sq_le hγ hγ1 hlam hlB'
    have h3 : 4 * Λ ≤ η := by
      rw [hηdef, c0, le_div_iff₀ (by positivity)]
      have : 4 * Λ * (lam * Λ) = 4 * (lam * Λ ^ 2) := by ring
      rw [this]; linarith
    linarith
  obtain ⟨-, -, h8c⟩ := lemma8_large hd hη1 hlam (by linarith [h.rho_le]) hlog w hw
  have hZ0 : ‖w 0 - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2 := by
    rw [hw0, zero_sub, norm_neg, norm_smul, hd.e₁_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_pow, show (2 * η) ^ 2 = 4 * η ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by have := sq_nonneg η; linarith) (by positivity)
  -- Phase A: entry time
  set T1 := ⌈1 / ρ⌉₊ with hT1
  set M0 := 17 * η / γ with hM0
  have hM00 : 0 ≤ M0 := by positivity
  have hAρ : 2 * h.A * ρ = γ * θ := by unfold WedgeHyp.A; rw [← hρdef]; field_simp
  have hagrow : ∀ t, (∀ s < t, θ < P z η (w s)) →
      2 * h.A * (1 - (1 - ρ) ^ t) ≤ ⟪w t, e₁⟫ := by
    intro t
    induction t with
    | zero => intro _; rw [hw0, inner_zero_left]; simp
    | succ t ih =>
      intro hout
      have ih := ih fun s hs => hout s (by omega)
      have hs := h.a_step (w t)
      rw [← hw] at hs
      have hP : γ * θ ≤ γ * P z η (w t) := mul_le_mul_of_nonneg_left (hout t (by omega)).le hγ.le
      have : (1 - ρ) * (2 * h.A * (1 - (1 - ρ) ^ t)) ≤ (1 - ρ) * ⟪w t, e₁⟫ :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      rw [pow_succ]
      have e : 2 * h.A * (1 - (1 - ρ) ^ t * (1 - ρ)) =
          (1 - ρ) * (2 * h.A * (1 - (1 - ρ) ^ t)) + 2 * h.A * ρ := by ring
      linarith
  have hexp1 : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]; linarith [exp_one_gt_d9]
  have haA : ∀ t, T1 ≤ t → (∀ s ≤ t, θ < P z η (w s)) → h.A ≤ ⟪w t, e₁⟫ := by
    intro t ht hout
    have h1 := hagrow t fun s hs => hout s hs.le
    have h2 : (1 - ρ) ^ t ≤ 1 / 2 := by
      refine (one_sub_pow_le_exp hρ1 t).trans (le_trans ?_ hexp1)
      apply exp_le_exp.2
      have : 1 / ρ ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast ht)
      rw [div_le_iff₀ hρ0] at this
      linarith
    have hApos := h.A_pos
    have h3 : 0 ≤ h.A * (1 - 2 * (1 - ρ) ^ t) := mul_nonneg hApos.le (by linarith)
    have e : 2 * h.A * (1 - (1 - ρ) ^ t) = h.A + h.A * (1 - 2 * (1 - ρ) ^ t) := by ring
    linarith
  have hm0 : (∀ s ≤ T1, θ < P z η (w s)) → -M0 ≤ mmin z (w T1) := by
    intro hout
    have hn' := (h8c 0 T1 hZ0 (Nat.zero_le _) fun s _ hs => hout s hs.le).2
    have : Nonempty (Fin n) := ⟨⟨0, hd.n_pos⟩⟩
    apply le_ciInf
    intro k
    have := abs_inner_z_le hd.norm_le k (w T1)
    linarith [neg_abs_le ⟪z k, w T1⟫]
  obtain ⟨τ, hτB, hτ⟩ := h.entry_time w hw T1 hM00 haA hm0
  -- the entry-time bound: `τ ≤ 1731 Λ²/γ⁴`
  set Q := Λ ^ 2 / γ ^ 4 with hQ
  have hmono : ∀ k : ℕ, k ≤ 4 → Λ / γ ^ k ≤ Q := by
    intro k hk
    rw [hQ, div_le_div_iff₀ (by positivity) (by positivity)]
    have : γ ^ 4 ≤ γ ^ k := pow_le_pow_of_le_one hγ.le hγ1 hk
    have : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ1 two_ne_zero
    exact mul_le_mul this ‹γ ^ 4 ≤ γ ^ k› (by positivity) (by positivity)
  have hQ1 : 1 ≤ Q := by
    rw [hQ, le_div_iff₀ (by positivity), one_mul]; linarith [le_self_pow₀ hΛ1 two_ne_zero]
  have hτQ : (τ : ℝ) ≤ 1731 * Q := by
    have hB : (h.entryBound T1 M0 : ℝ) = T1 + h.L1 M0 + h.Jn * WedgeHyp.Mn γ n := by
      simp [WedgeHyp.entryBound]
    -- T₁ ≤ 1/ρ + 1 = 256 Λ/γ⁴ + 1
    have hT1b : (T1 : ℝ) ≤ 257 * Q := by
      have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / ρ)).le
      have e : 1 / ρ = 256 * (Λ / γ ^ 4) := by rw [hρ]; field_simp
      have := hmono 4 le_rfl
      rw [hT1]; linarith
    -- L₁ ≤ U + 68n/γ³ + 2
    have hL1b : (h.L1 M0 : ℝ) ≤ 1154 * Q := by
      have hD : M0 / h.D = 68 * n / γ ^ 3 := by
        rw [hM0]; unfold WedgeHyp.D; field_simp; ring
      have hU : 32 * (1 + log (2 * n)) / γ ^ 4 ≤ 64 * Λ / γ ^ 2 := by
        refine le_trans ?_ hKΛ
        unfold Kstar
        have : 0 ≤ 4 * (n : ℝ) / γ ^ 2 := by positivity
        linarith
      have hn16 : (n : ℝ) ≤ 16 * Λ := by
        have : 4 * (n : ℝ) / γ ^ 2 ≤ 64 * Λ / γ ^ 2 := by
          refine le_trans ?_ hKΛ
          unfold Kstar
          have : 0 ≤ 32 * (1 + log (2 * n)) / γ ^ 4 := by
            have : 0 ≤ log (2 * n) := log_nonneg (by linarith)
            positivity
          linarith
        rw [div_le_div_iff_of_pos_right (by positivity)] at this
        linarith
      have h68 : 68 * (n : ℝ) / γ ^ 3 ≤ 1088 * (Λ / γ ^ 3) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]; linarith
      have hfl : (h.L1 M0 : ℝ) ≤ 32 * (1 + log (2 * n)) / γ ^ 4 + M0 / h.D + 2 := by
        unfold WedgeHyp.L1
        push_cast
        have : 0 ≤ 32 * (1 + log (2 * n)) / γ ^ 4 + M0 / h.D + 1 := by
          have : 0 ≤ log (2 * n) := log_nonneg (by linarith)
          have := h.D_pos
          positivity
        linarith [Nat.floor_le this]
      have e1 : 64 * Λ / γ ^ 2 = 64 * (Λ / γ ^ 2) := by ring
      have := hmono 2 (by norm_num)
      have := hmono 3 (by norm_num)
      rw [hD] at hfl
      linarith
    -- M ≤ K_* - 1 ≤ 64 Λ/γ²
    have hMb : (WedgeHyp.Mn γ n : ℝ) ≤ 64 * (Λ / γ ^ 2) := by
      unfold WedgeHyp.Mn
      push_cast
      have := Nat.floor_le (by linarith : (0 : ℝ) ≤ Kstar γ n - 2)
      have e1 : 64 * Λ / γ ^ 2 = 64 * (Λ / γ ^ 2) := by ring
      linarith
    -- J ≤ 4Λ/γ² + 1
    have hJb : (h.Jn : ℝ) ≤ 4 * (Λ / γ ^ 2) + 1 := by
      unfold WedgeHyp.Jn
      push_cast
      have hq : γ ^ 2 / 4 ≤ log (1 + γ ^ 2 / 2) := by
        have := half_le_log_one_add (by positivity : (0 : ℝ) ≤ γ ^ 2 / 2) (by linarith)
        linarith
      have hq0 : 0 < γ ^ 2 / 4 := by positivity
      have hlogX : log (2 * η / (γ * h.A)) ≤ Λ := by
        rw [hA, show γ * (8 * Λ / γ) = 8 * Λ by field_simp]
        have : η ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
        have hle : 2 * η / (8 * Λ) ≤ 1 / lam :=
          calc 2 * η / (8 * Λ) ≤ 2 * η / 8 :=
                div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
            _ ≤ η := by linarith
            _ ≤ 1 / lam := this
        exact log_le_log (div_pos (by linarith) (by linarith)) hle
      have hx : log (2 * η / (γ * h.A)) / log (1 + γ ^ 2 / 2) ≤ 4 * (Λ / γ ^ 2) := by
        calc log (2 * η / (γ * h.A)) / log (1 + γ ^ 2 / 2) ≤ Λ / log (1 + γ ^ 2 / 2) :=
              div_le_div_of_nonneg_right hlogX (by linarith)
          _ ≤ Λ / (γ ^ 2 / 4) := div_le_div_of_nonneg_left hΛ0.le hq0 hq
          _ = 4 * (Λ / γ ^ 2) := by field_simp
      have := Nat.floor_le_floor hx
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 * (Λ / γ ^ 2))
      have : (⌊log (2 * η / (γ * h.A)) / log (1 + γ ^ 2 / 2)⌋₊ : ℝ) ≤
          ⌊4 * (Λ / γ ^ 2)⌋₊ := by exact_mod_cast ‹_ ≤ _›
      linarith
    have hJM : (h.Jn : ℝ) * WedgeHyp.Mn γ n ≤ 320 * Q := by
      have := mul_le_mul hJb hMb (by positivity) (by positivity)
      have e : (4 * (Λ / γ ^ 2) + 1) * (64 * (Λ / γ ^ 2)) =
          256 * Q + 64 * (Λ / γ ^ 2) := by rw [hQ]; field_simp; ring
      have := hmono 2 (by norm_num)
      linarith
    have : (τ : ℝ) ≤ h.entryBound T1 M0 := by exact_mod_cast hτB
    rw [hB] at this
    linarith
  -- conclusion
  have hlε : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hτt : τ ≤ t := by
    have : (τ : ℝ) ≤ t := by
      have h1 : 1731 * Q ≤ 2000 / γ ^ 4 * Λ * (Λ + log (1 / ε)) := by
        rw [hQ]
        have : 0 ≤ 2000 / γ ^ 4 * Λ * log (1 / ε) := by positivity
        have e : 2000 / γ ^ 4 * Λ * (Λ + log (1 / ε)) =
            2000 * (Λ ^ 2 / γ ^ 4) + 2000 / γ ^ 4 * Λ * log (1 / ε) := by ring
        have : 0 ≤ Λ ^ 2 / γ ^ 4 := by positivity
        linarith
      linarith
    exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k, t = τ + k := ⟨t - τ, by omega⟩
  have hk : (Λ + log (1 / ε)) / ρ ≤ k := by
    have e : (Λ + log (1 / ε)) / ρ = 256 / γ ^ 4 * Λ * (Λ + log (1 / ε)) := by
      rw [hρ]; field_simp
    rw [e]
    push_cast at ht
    have h1 : (τ : ℝ) ≤ 1744 / γ ^ 4 * Λ * (Λ + log (1 / ε)) := by
      have : 1731 * Q ≤ 1744 / γ ^ 4 * Λ * (Λ + log (1 / ε)) := by
        rw [hQ]
        have : 0 ≤ 1744 / γ ^ 4 * Λ * log (1 / ε) := by positivity
        have e : 1744 / γ ^ 4 * Λ * (Λ + log (1 / ε)) =
            1744 * (Λ ^ 2 / γ ^ 4) + 1744 / γ ^ 4 * Λ * log (1 / ε) := by ring
        have : 0 ≤ Λ ^ 2 / γ ^ 4 := by positivity
        linarith
      linarith
    have e2 : 2000 / γ ^ 4 * Λ * (Λ + log (1 / ε)) =
        1744 / γ ^ 4 * Λ * (Λ + log (1 / ε)) + 256 / γ ^ 4 * Λ * (Λ + log (1 / ε)) := by ring
    linarith
  have hρk : Λ + log (1 / ε) ≤ ρ * k := by
    rw [div_le_iff₀ hρ0] at hk; linarith
  exact phaseB hd hlam hlsmall hη hη1 hρ1 hK1 hK2 hK4 w hw hw0 τ hτ hε0 k hρk
