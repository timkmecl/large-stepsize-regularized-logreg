/-
Lemma 8 of the paper: a potential outside the stable set.

The paper's "for every t < τ" (τ the entry time into `{P ≤ θ₀}`) is expressed by the
hypothesis `θ < P(w_t)` at the times concerned; the one-step inequalities only need it
at time `t` itself.
-/
import LogReg.Lemma6

open Real Set Finset Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {z : Fin n → E}

/-- The entropy inequality (7): `⟪w, v(w)⟫ ≤ P(w) log(η / P(w))`. -/
lemma inner_v_le (hn : 0 < n) {η : ℝ} (hη : 0 < η) (w : E) :
    ⟪v z η w, w⟫ ≤ P z η w * log (η / P z η w) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s : Fin n → ℝ := fun i => sig ⟪z i, w⟫ with hs
  set S := ∑ i, s i with hS
  have hs0 : ∀ i, 0 < s i := fun i => sig_pos _
  have hS0 : 0 < S := Finset.sum_pos (fun i _ => hs0 i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- margins are at most log(1/s)
  have h1 : ⟪v z η w, w⟫ ≤ η / n * ∑ i, s i * log (s i)⁻¹ := by
    rw [inner_v]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_log_inv_sig _) (hs0 i).le
  -- Jensen for the concave logarithm
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ)
    (w := fun i => s i / S) (p := fun i => (s i)⁻¹) (fun i _ => (div_pos (hs0 i) hS0).le)
    (by rw [← Finset.sum_div, div_self hS0.ne']) (fun i _ => inv_pos.2 (hs0 i))
  simp only [smul_eq_mul] at hJ
  have hsum : ∑ i, s i / S * (s i)⁻¹ = n / S := by
    rw [show (n : ℝ) / S = ∑ _i : Fin n, 1 / S by simp [div_eq_mul_inv]]
    exact Finset.sum_congr rfl fun i _ => by field_simp [(hs0 i).ne']
  rw [hsum] at hJ
  have h2 : ∑ i, s i * log (s i)⁻¹ ≤ S * log (n / S) := by
    have : ∑ i, s i * log (s i)⁻¹ = S * ∑ i, s i / S * log (s i)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hJ hS0.le
  have hP : P z η w = η / n * S := P_eq_sum η w
  have hηP : η / P z η w = n / S := by rw [hP]; field_simp
  rw [hηP, hP]
  calc ⟪v z η w, w⟫ ≤ η / n * ∑ i, s i * log (s i)⁻¹ := h1
    _ ≤ η / n * (S * log (n / S)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = η / n * S * log (n / S) := by ring

variable {γ : ℝ} {e₁ : E}

/-- **Lemma 8, inequality (8).** For every `t` with `P(w_t) > θ`:
`Z_{t+1} ≤ Z_t - 2P_t(R - ln(η/θ) - η/2) - ρ‖w_t‖² + 2ρ(R/γ + η)‖w_t‖`,
where `Z = ‖w - (R/γ)e₁‖²`. -/
theorem Z_step (hd : Separable z γ e₁) {η lam θ R : ℝ} (hη : 1 ≤ η) (hlam : 0 ≤ lam)
    (hρ1 : η * lam ≤ 1) (hR : 0 ≤ R) (hθ : 0 < θ) (w : E) (hout : θ < P z η w) :
    ‖gdStep z η lam w - (R / γ) • e₁‖ ^ 2 ≤ ‖w - (R / γ) • e₁‖ ^ 2
      - 2 * P z η w * (R - log (η / θ) - η / 2) - η * lam * ‖w‖ ^ 2
      + 2 * (η * lam) * (R / γ + η) * ‖w‖ := by
  have hη0 : 0 < η := by linarith
  have hγ := hd.gamma_pos
  set ρ := η * lam with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hη0.le hlam
  set U : E := (R / γ) • e₁ with hUdef
  set Pw := P z η w with hPw
  set vw := v z η w with hvw
  have hP0 : 0 < Pw := hθ.trans hout
  have hPη : Pw ≤ η := (P_lt hd.n_pos hη0 w).le
  have hvP : ‖vw‖ ≤ Pw := norm_v_le hd.norm_le hη0.le w
  have hU : ‖U‖ = R / γ := by
    rw [hUdef, norm_smul, hd.e₁_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- decomposition of the step
  have hstep : gdStep z η lam w - U = ((w - U) + vw) - ρ • w := by
    rw [gdStep_eq, sub_smul, one_smul]; simp only [hρ]; abel
  -- first term
  have hent : ⟪vw, w⟫ ≤ Pw * log (η / θ) := by
    refine (inner_v_le hd.n_pos hη0 w).trans ?_
    apply mul_le_mul_of_nonneg_left _ hP0.le
    exact log_le_log (by positivity) (div_le_div_of_nonneg_left hη0.le hθ hout.le)
  have hUv : R * Pw ≤ ⟪vw, U⟫ := by
    rw [hUdef, real_inner_smul_right]
    have := inner_v_e₁ hd.sep hη0.le w
    calc R * Pw = R / γ * (γ * Pw) := by field_simp
      _ ≤ R / γ * ⟪vw, e₁⟫ := mul_le_mul_of_nonneg_left this (by positivity)
  have hv2 : ‖vw‖ ^ 2 ≤ η * Pw := by
    have : ‖vw‖ ^ 2 ≤ Pw ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvP 2
    nlinarith
  have hA : ‖(w - U) + vw‖ ^ 2 ≤ ‖w - U‖ ^ 2 + 2 * Pw * log (η / θ) - 2 * R * Pw + η * Pw := by
    rw [norm_add_sq_real, inner_sub_left, real_inner_comm vw w, real_inner_comm vw U]
    nlinarith
  -- second term
  have hB : -2 * ρ * ⟪(w - U) + vw, w⟫ + ρ ^ 2 * ‖w‖ ^ 2 ≤
      -ρ * ‖w‖ ^ 2 + 2 * ρ * (R / γ + η) * ‖w‖ := by
    have e1 : ⟪(w - U) + vw, w⟫ = ‖w‖ ^ 2 - ⟪U - vw, w⟫ := by
      rw [inner_add_left, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have e2 : ⟪U - vw, w⟫ ≤ (R / γ + η) * ‖w‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc ‖U - vw‖ ≤ ‖U‖ + ‖vw‖ := norm_sub_le _ _
        _ ≤ R / γ + η := by rw [hU]; linarith
    rw [e1]
    have : ρ ^ 2 * ‖w‖ ^ 2 ≤ ρ * ‖w‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    nlinarith
  have hexp : ‖gdStep z η lam w - U‖ ^ 2 =
      ‖(w - U) + vw‖ ^ 2 - 2 * ρ * ⟪(w - U) + vw, w⟫ + ρ ^ 2 * ‖w‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hρ0, mul_pow]
    ring
  rw [hexp]
  nlinarith

/-! ### Large stepsizes: `R = 2η` -/

section large

variable {η lam θ : ℝ}

/-- Hypotheses of Lemma 8 for large stepsizes: `ρ ≤ 1/2` and `2 ln(η/θ₀) ≤ η`.
(The paper also assumes `η ≥ n`; the formal proof does not need it.) -/
structure LargeHyp (z : Fin n → E) (γ : ℝ) (e₁ : E) (η lam θ : ℝ) : Prop where
  sep : Separable z γ e₁
  one_le_eta : 1 ≤ η
  lam_nonneg : 0 ≤ lam
  rho_le : η * lam ≤ 1 / 2
  theta_pos : 0 < θ
  log_le : 2 * log (η / θ) ≤ η

namespace LargeHyp

variable (h : LargeHyp z γ e₁ η lam θ)
include h

lemma eta_pos : 0 < η := by linarith [h.one_le_eta]
lemma rho_nonneg : 0 ≤ η * lam := mul_nonneg h.eta_pos.le h.lam_nonneg

/-- Inequality (9): `Z_{t+1} ≤ Z_t - 2ηP_t - ρ‖w_t‖² + (6ρη/γ)‖w_t‖`, with `R = 2η`. -/
theorem Z_step_large (w : E) (hout : θ < P z η w) :
    ‖gdStep z η lam w - (2 * η / γ) • e₁‖ ^ 2 ≤ ‖w - (2 * η / γ) • e₁‖ ^ 2
      - 2 * η * P z η w - η * lam * ‖w‖ ^ 2 + 6 * (η * lam) * η / γ * ‖w‖ := by
  have hγ := h.sep.gamma_pos
  have hγ1 := h.sep.gamma_le_one
  have hη := h.eta_pos
  have := Z_step h.sep h.one_le_eta h.lam_nonneg (by linarith [h.rho_le]) (R := 2 * η)
    (by linarith) h.theta_pos w hout
  have hP0 : 0 < P z η w := h.theta_pos.trans hout
  have c1 : η ≤ 2 * η - log (η / θ) - η / 2 := by linarith [h.log_le]
  have c2 : 2 * η / γ + η ≤ 3 * η / γ := by
    rw [div_add' _ _ _ hγ.ne', div_le_div_iff_of_pos_right hγ]; nlinarith
  have c3 : 2 * (η * lam) * (2 * η / γ + η) * ‖w‖ ≤ 6 * (η * lam) * η / γ * ‖w‖ := by
    have : 2 * (η * lam) * (2 * η / γ + η) ≤ 6 * (η * lam) * η / γ := by
      have := mul_le_mul_of_nonneg_left c2 (by have := h.rho_nonneg; positivity :
        (0 : ℝ) ≤ 2 * (η * lam))
      calc 2 * (η * lam) * (2 * η / γ + η) ≤ 2 * (η * lam) * (3 * η / γ) := this
        _ = 6 * (η * lam) * η / γ := by ring
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have c4 : 2 * P z η w * η ≤ 2 * P z η w * (2 * η - log (η / θ) - η / 2) :=
    mul_le_mul_of_nonneg_left c1 (by positivity)
  rw [show 2 * η / γ = 2 * η / γ from rfl] at this
  nlinarith

/-- `‖w‖ ≥ √Z - 2η/γ`, in squared form. -/
lemma Z_le_sq (w : E) :
    ‖w - (2 * η / γ) • e₁‖ ≤ ‖w‖ + 2 * η / γ := by
  have hγ := h.sep.gamma_pos
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, h.sep.e₁_norm, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by have := h.eta_pos; positivity)]

/-- **Lemma 8 (a).** If `P(w_t) > θ` and `Z_t > Z_* = 196η²/γ²`, then
`Z_{t+1} ≤ (1 - ρ/3) Z_t`. -/
theorem part_a (w : E) (hout : θ < P z η w)
    (hZ : 196 * η ^ 2 / γ ^ 2 < ‖w - (2 * η / γ) • e₁‖ ^ 2) :
    ‖gdStep z η lam w - (2 * η / γ) • e₁‖ ^ 2 ≤ (1 - η * lam / 3) * ‖w - (2 * η / γ) • e₁‖ ^ 2 := by
  have hγ := h.sep.gamma_pos
  have hη := h.eta_pos
  have hρ := h.rho_nonneg
  have hs := h.Z_step_large w hout
  have hP0 : 0 < P z η w := h.theta_pos.trans hout
  set W := ‖w‖ with hW
  set Z := ‖w - (2 * η / γ) • e₁‖ ^ 2 with hZdef
  set a := η / γ with ha
  have ha0 : 0 < a := by positivity
  have hsq : Z ≤ (W + 2 * a) ^ 2 := by
    rw [hZdef]
    have := h.Z_le_sq w
    rw [show 2 * η / γ = 2 * a by rw [ha]; ring] at this ⊢
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hZ' : (14 * a) ^ 2 < Z := by
    rw [show (14 * a) ^ 2 = 196 * η ^ 2 / γ ^ 2 by rw [ha]; ring]; exact hZ
  have hW12 : 12 * a < W := by
    have : 14 * a < W + 2 * a := by
      have := hZ'.trans_le hsq
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    linarith
  have hlin : 6 * (η * lam) * η / γ * W ≤ η * lam * W ^ 2 / 2 := by
    have : 6 * (η * lam) * η / γ * W = η * lam * (6 * a * W) := by rw [ha]; ring
    rw [this]
    have : 6 * a * W ≤ W ^ 2 / 2 := by nlinarith
    nlinarith
  have hZW : Z ≤ 49 / 36 * W ^ 2 := by nlinarith
  have : η * lam * W ^ 2 / 2 ≥ η * lam / 3 * Z := by nlinarith
  rw [hZdef] at *
  nlinarith

omit h in
/-- `log (max 1 r) ≤ max 0 (log r)` (so that `ln⁺` appears in part (b)). -/
lemma log_max_one_le (r : ℝ) : log (max 1 r) ≤ max 0 (log r) := by
  rcases le_total r 1 with hr | hr
  · rw [max_eq_left hr, log_one]; exact le_max_left _ _
  · rw [max_eq_right hr]; exact le_max_right _ _

/-- **Lemma 8 (b).** Let `T = min{t₀, τ}` be the first time with `Z_t ≤ Z_*` or
`P(w_t) ≤ θ`. Then `T ≤ 1 + (6/ρ) ln⁺(γ‖w₀‖/(12η))`, and `Z_t ≤ Z_0` for `t ≤ T`. -/
theorem part_b (hlam : 0 < lam) (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ T : ℕ, (T : ℝ) ≤ 1 + 6 / (η * lam) * max 0 (log (γ * ‖w 0‖ / (12 * η))) ∧
      (‖w T - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2 ∨ P z η (w T) ≤ θ) ∧
      (∀ t < T, 196 * η ^ 2 / γ ^ 2 < ‖w t - (2 * η / γ) • e₁‖ ^ 2 ∧ θ < P z η (w t)) ∧
      (∀ t ≤ T, ‖w t - (2 * η / γ) • e₁‖ ^ 2 ≤ ‖w 0 - (2 * η / γ) • e₁‖ ^ 2) := by
  have hγ := h.sep.gamma_pos
  have hη := h.eta_pos
  set ρ := η * lam with hρdef
  have hρ : 0 < ρ := mul_pos hη hlam
  have hρ1 : ρ ≤ 1 / 2 := h.rho_le
  set Z : ℕ → ℝ := fun t => ‖w t - (2 * η / γ) • e₁‖ ^ 2 with hZ
  set Zs := 196 * η ^ 2 / γ ^ 2 with hZs
  have hZs0 : 0 < Zs := by positivity
  set Q : ℕ → Prop := fun t => Z t ≤ Zs ∨ P z η (w t) ≤ θ with hQ
  -- decay while neither event has happened
  have hdecay : ∀ t, (∀ s < t, ¬ Q s) → Z t ≤ (1 - ρ / 3) ^ t * Z 0 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hnot := ht t (Nat.lt_succ_self t)
      simp only [hQ, not_or, not_le] at hnot
      have := h.part_a (w t) hnot.2 hnot.1
      rw [← hw] at this
      have ih' := ih fun s hs => ht s (Nat.lt_succ_of_lt hs)
      calc Z (t + 1) ≤ (1 - ρ / 3) * Z t := this
        _ ≤ (1 - ρ / 3) * ((1 - ρ / 3) ^ t * Z 0) :=
            mul_le_mul_of_nonneg_left ih' (by linarith)
        _ = (1 - ρ / 3) ^ (t + 1) * Z 0 := by ring
  have hpowexp : ∀ t : ℕ, (1 - ρ / 3) ^ t ≤ exp (-(ρ / 3) * t) := by
    intro t
    rw [mul_comm, exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(ρ / 3))]) t
  have hex : ∃ t, Q t := by
    by_contra hcon
    push Not at hcon
    have hlim : Tendsto (fun t : ℕ => (1 - ρ / 3) ^ t * Z 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
        (Z 0)
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hZs0)).exists
    have := hdecay N fun s _ => hcon s
    have hnot := hcon N
    simp only [hQ, not_or, not_le] at hnot
    linarith [hnot.1]
  classical
  let T := Nat.find hex
  have hTQ : Q T := Nat.find_spec hex
  have hbefore : ∀ t < T, ¬ Q t := fun t ht => Nat.find_min hex ht
  refine ⟨T, ?_, hTQ, ?_, ?_⟩
  · -- the bound on T
    rcases Nat.eq_zero_or_pos T with hT0 | hT0
    · rw [hT0]; simp only [Nat.cast_zero]; positivity
    · obtain ⟨T', hT'⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      have hnot := hbefore T' (by omega)
      simp only [hQ, not_or, not_le] at hnot
      have hdec := hdecay T' fun s hs => hbefore s (by omega)
      -- Z_0 ≤ Z_* max(1,r)²
      set r := γ * ‖w 0‖ / (12 * η) with hr
      have hr0 : 0 ≤ r := by positivity
      have hZ0 : Z 0 ≤ Zs * max 1 r ^ 2 := by
        have hb := h.Z_le_sq (w 0)
        have hm1 : 1 ≤ max 1 r := le_max_left _ _
        have hmr : r ≤ max 1 r := le_max_right _ _
        have hsq : Z 0 ≤ (‖w 0‖ + 2 * η / γ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        have key : ‖w 0‖ + 2 * η / γ ≤ 14 * η / γ * max 1 r := by
          have h12 : ‖w 0‖ = 12 * η / γ * r := by rw [hr]; field_simp
          rcases le_total r 1 with hr1 | hr1
          · rw [max_eq_left hr1, h12]
            have : 12 * η / γ * r ≤ 12 * η / γ := mul_le_of_le_one_right (by positivity) hr1
            have : 12 * η / γ + 2 * η / γ = 14 * η / γ := by ring
            linarith
          · rw [max_eq_right hr1, h12]
            have : 2 * η / γ ≤ 2 * η / γ * r := le_mul_of_one_le_right (by positivity) hr1
            have : 12 * η / γ * r + 2 * η / γ * r = 14 * η / γ * r := by ring
            linarith
        calc Z 0 ≤ (‖w 0‖ + 2 * η / γ) ^ 2 := hsq
          _ ≤ (14 * η / γ * max 1 r) ^ 2 :=
              pow_le_pow_left₀ (by positivity) key 2
          _ = Zs * max 1 r ^ 2 := by rw [hZs]; ring
      have hchain : Zs < exp (-(ρ / 3) * T') * (Zs * max 1 r ^ 2) := by
        calc Zs < Z T' := hnot.1
          _ ≤ (1 - ρ / 3) ^ T' * Z 0 := hdec
          _ ≤ exp (-(ρ / 3) * T') * Z 0 :=
              mul_le_mul_of_nonneg_right (hpowexp T') (by positivity)
          _ ≤ exp (-(ρ / 3) * T') * (Zs * max 1 r ^ 2) :=
              mul_le_mul_of_nonneg_left hZ0 (exp_pos _).le
      have hm0 : 0 < max 1 r := lt_of_lt_of_le one_pos (le_max_left _ _)
      have h1 : 1 < exp (-(ρ / 3) * T') * max 1 r ^ 2 := by
        have : Zs * 1 < Zs * (exp (-(ρ / 3) * T') * max 1 r ^ 2) := by nlinarith
        exact lt_of_mul_lt_mul_left this hZs0.le
      have h2 : exp (-(ρ / 3) * T') * max 1 r ^ 2 = exp (-(ρ / 3) * T' + 2 * log (max 1 r)) := by
        rw [exp_add, show (2 : ℝ) * log (max 1 r) = log (max 1 r ^ 2) by
          rw [log_pow]; norm_num, exp_log (by positivity)]
      rw [h2] at h1
      have h3 : 0 < -(ρ / 3) * T' + 2 * log (max 1 r) := by
        by_contra hc; push Not at hc; linarith [exp_le_one_iff.2 hc]
      have h4 := log_max_one_le r
      have h5 : (T' : ℝ) < 6 / ρ * max 0 (log r) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hρ]; nlinarith
      rw [hT']; push_cast; linarith
  · intro t ht
    have := hbefore t ht
    simp only [hQ, not_or, not_le] at this
    exact this
  · intro t ht
    have := hdecay t fun s hs => hbefore s (by omega)
    have : (1 - ρ / 3) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hZ00 : 0 ≤ Z 0 := by positivity
    simp only [hZ] at *
    nlinarith

/-- **Lemma 8 (c).** If `Z_{t₀} ≤ Z_*` and `P(w_s) > θ` for `t₀ ≤ s < t`, then
`Z_t ≤ 201 η²/γ²` and `‖w_t‖ ≤ 17 η/γ`. -/
theorem part_c (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (t₀ t : ℕ)
    (h0 : ‖w t₀ - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2) (ht : t₀ ≤ t)
    (hout : ∀ s, t₀ ≤ s → s < t → θ < P z η (w s)) :
    ‖w t - (2 * η / γ) • e₁‖ ^ 2 ≤ 201 * η ^ 2 / γ ^ 2 ∧ ‖w t‖ ≤ 17 * η / γ := by
  have hγ := h.sep.gamma_pos
  have hη := h.eta_pos
  have hρ := h.rho_nonneg
  have hρ1 := h.rho_le
  set a := η / γ with ha
  have ha0 : 0 < a := by positivity
  have hZs : 196 * η ^ 2 / γ ^ 2 = 196 * a ^ 2 := by rw [ha]; ring
  -- invariant: Z ≤ Z_* + 4.5 a²
  have inv : ∀ s, t₀ ≤ s → s ≤ t → ‖w s - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * a ^ 2 + 9 / 2 * a ^ 2 := by
    intro s hs hst
    induction s, hs using Nat.le_induction with
    | base => rw [← hZs]; linarith [sq_nonneg a]
    | succ s hs ih =>
      have ih := ih (by omega)
      have hos := hout s hs (by omega)
      rw [hw]
      by_cases hcase : ‖w s - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * a ^ 2
      · have hst := h.Z_step_large (w s) hos
        have hP0 : 0 < P z η (w s) := h.theta_pos.trans hos
        set W := ‖w s‖
        have hq : -(η * lam) * W ^ 2 + 6 * (η * lam) * η / γ * W ≤ 9 * (η * lam) * a ^ 2 := by
          have : 6 * (η * lam) * η / γ * W = η * lam * (6 * a * W) := by rw [ha]; ring
          rw [this]; nlinarith [sq_nonneg (W - 3 * a)]
        nlinarith
      · push Not at hcase
        have := h.part_a (w s) hos (by rw [hZs]; exact hcase)
        have : (1 - η * lam / 3) * ‖w s - (2 * η / γ) • e₁‖ ^ 2 ≤ ‖w s - (2 * η / γ) • e₁‖ ^ 2 := by
          have : 0 ≤ ‖w s - (2 * η / γ) • e₁‖ ^ 2 := by positivity
          nlinarith
        linarith
  have hZt := inv t ht le_rfl
  refine ⟨by rw [show 201 * η ^ 2 / γ ^ 2 = 201 * a ^ 2 by rw [ha]; ring]; linarith [sq_nonneg a], ?_⟩
  have h15 : ‖w t - (2 * η / γ) • e₁‖ ≤ 15 * a := by
    have : ‖w t - (2 * η / γ) • e₁‖ ^ 2 ≤ (15 * a) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 this
  have hU : ‖(2 * η / γ) • e₁‖ = 2 * a := by
    rw [norm_smul, h.sep.e₁_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), ha]
    ring
  calc ‖w t‖ = ‖(w t - (2 * η / γ) • e₁) + (2 * η / γ) • e₁‖ := by rw [sub_add_cancel]
    _ ≤ ‖w t - (2 * η / γ) • e₁‖ + ‖(2 * η / γ) • e₁‖ := norm_add_le _ _
    _ ≤ 15 * a + 2 * a := by rw [hU]; linarith
    _ = 17 * η / γ := by rw [ha]; ring

end LargeHyp

end large

/-! ### Moderate stepsizes -/

/-- **Lemma 8 (d).** Take `R = η + ln(η/θ)`. If `λ(R/γ + η)² ≤ θ/2`, then GD enters
`{P ≤ θ}` within `2‖w₀ - (R/γ)e₁‖²/(ηθ)` steps. -/
theorem lemma8_d (hd : Separable z γ e₁) {η lam θ : ℝ} (hη : 1 ≤ η) (hlam : 0 ≤ lam)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hcond : lam * ((η + log (η / θ)) / γ + η) ^ 2 ≤ θ / 2)
    (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ t : ℕ, (t : ℝ) ≤ 2 * ‖w 0 - ((η + log (η / θ)) / γ) • e₁‖ ^ 2 / (η * θ) ∧
      P z η (w t) ≤ θ := by
  have hγ := hd.gamma_pos
  have hη0 : 0 < η := by linarith
  set R := η + log (η / θ) with hRdef
  have hlogpos : 0 ≤ log (η / θ) := log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
  have hR : η ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hA : η ≤ R / γ + η := by
    have : 0 ≤ R / γ := by positivity
    linarith
  have hA1 : 1 ≤ R / γ + η := by linarith
  -- ρ ≤ θ/2 ≤ 1
  have hρ1 : η * lam ≤ 1 := by
    have : η * lam ≤ lam * (R / γ + η) ^ 2 := by
      have : η ≤ (R / γ + η) ^ 2 := by nlinarith
      nlinarith
    linarith
  set Z : ℕ → ℝ := fun t => ‖w t - (R / γ) • e₁‖ ^ 2 with hZ
  -- one step outside decreases Z by ηθ/2
  have hdec : ∀ t, θ < P z η (w t) → Z (t + 1) ≤ Z t - η * θ / 2 := by
    intro t hout
    have hs := Z_step hd hη hlam hρ1 hR0 hθ (w t) hout
    rw [← hw] at hs
    have hcoef : R - log (η / θ) - η / 2 = η / 2 := by rw [hRdef]; ring
    rw [hcoef] at hs
    set W := ‖w t‖
    have hq : -(η * lam) * W ^ 2 + 2 * (η * lam) * (R / γ + η) * W ≤
        η * (lam * (R / γ + η) ^ 2) := by
      nlinarith [sq_nonneg (W - (R / γ + η)), mul_nonneg hη0.le hlam]
    have : η * (lam * (R / γ + η) ^ 2) ≤ η * (θ / 2) := mul_le_mul_of_nonneg_left hcond hη0.le
    have : 2 * P z η (w t) * (η / 2) ≥ η * θ := by nlinarith
    simp only [hZ]
    nlinarith
  set X := 2 * Z 0 / (η * θ) with hX
  have hX0 : 0 ≤ X := by positivity
  by_contra hcon
  push Not at hcon
  set N := ⌊X⌋₊ with hN
  have hall : ∀ t ≤ N, θ < P z η (w t) := fun t ht =>
    hcon t ((Nat.cast_le.2 ht).trans (Nat.floor_le hX0))
  have hZN : ∀ t, t ≤ N + 1 → Z t ≤ Z 0 - t * (η * θ / 2) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have := hdec t (hall t (by omega))
      have := ih (by omega)
      push_cast
      linarith
  have hZN1 := hZN (N + 1) le_rfl
  push_cast at hZN1
  have hlt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hZ0 : Z 0 = X * (η * θ) / 2 := by rw [hX]; field_simp
  have hpos : 0 ≤ Z (N + 1) := by positivity
  have := mul_lt_mul_of_pos_right hlt (mul_pos hη0 hθ)
  nlinarith

/-! ### Lemma 8 with `θ = θ₀`, as stated in the paper -/

lemma theta0_pos (hd : Separable z γ e₁) {η : ℝ} (hη : 0 < η) : 0 < theta0 γ η n := by
  unfold theta0
  have := hd.gamma_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have : 0 < min 1 (η / n) := lt_min one_pos (by positivity)
  positivity

lemma theta0_le_one (hd : Separable z γ e₁) (η : ℝ) : theta0 γ η n ≤ 1 := by
  unfold theta0
  have h1 := hd.gamma_le_one
  have h0 := hd.gamma_pos
  have : γ ^ 2 / 16 ≤ 1 := by nlinarith
  calc γ ^ 2 / 16 * min 1 (η / n) ≤ γ ^ 2 / 16 * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ ≤ 1 := by linarith

/-- **Lemma 8, (8)** with `θ = θ₀`: for every `t < τ`, i.e. with `P(w_t) > θ₀`. -/
theorem lemma8_ineq (hd : Separable z γ e₁) {η lam R : ℝ} (hη : 1 ≤ η) (hlam : 0 ≤ lam)
    (hρ1 : η * lam ≤ 1) (hR : 0 < R) (w : E) (hout : theta0 γ η n < P z η w) :
    ‖gdStep z η lam w - (R / γ) • e₁‖ ^ 2 ≤ ‖w - (R / γ) • e₁‖ ^ 2
      - 2 * P z η w * (R - log (η / theta0 γ η n) - η / 2) - η * lam * ‖w‖ ^ 2
      + 2 * (η * lam) * (R / γ + η) * ‖w‖ :=
  Z_step hd hη hlam hρ1 hR.le (theta0_pos hd (by linarith)) w hout

/-- **Lemma 8 (a)–(c)** (large stepsizes) with `θ = θ₀`. The paper also assumes `η ≥ n`,
which is not needed. -/
theorem lemma8_large (hd : Separable z γ e₁) {η lam : ℝ} (hη : 1 ≤ η) (hlam : 0 < lam)
    (hρ : η * lam ≤ 1 / 2) (hlog : 2 * log (η / theta0 γ η n) ≤ η)
    (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    -- (a)
    (∀ t, theta0 γ η n < P z η (w t) →
      196 * η ^ 2 / γ ^ 2 < ‖w t - (2 * η / γ) • e₁‖ ^ 2 →
      ‖w (t + 1) - (2 * η / γ) • e₁‖ ^ 2 ≤ (1 - η * lam / 3) * ‖w t - (2 * η / γ) • e₁‖ ^ 2) ∧
    -- (b)
    (∃ T : ℕ, (T : ℝ) ≤ 1 + 6 / (η * lam) * max 0 (log (γ * ‖w 0‖ / (12 * η))) ∧
      (‖w T - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2 ∨ P z η (w T) ≤ theta0 γ η n) ∧
      (∀ t < T, 196 * η ^ 2 / γ ^ 2 < ‖w t - (2 * η / γ) • e₁‖ ^ 2 ∧
        theta0 γ η n < P z η (w t)) ∧
      (∀ t ≤ T, ‖w t - (2 * η / γ) • e₁‖ ^ 2 ≤ ‖w 0 - (2 * η / γ) • e₁‖ ^ 2)) ∧
    -- (c)
    (∀ t₀ t, ‖w t₀ - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2 → t₀ ≤ t →
      (∀ s, t₀ ≤ s → s < t → theta0 γ η n < P z η (w s)) →
      ‖w t - (2 * η / γ) • e₁‖ ^ 2 ≤ 201 * η ^ 2 / γ ^ 2 ∧ ‖w t‖ ≤ 17 * η / γ) := by
  have h : LargeHyp z γ e₁ η lam (theta0 γ η n) :=
    ⟨hd, hη, hlam.le, hρ, theta0_pos hd (by linarith), hlog⟩
  refine ⟨fun t hout hZ => ?_, h.part_b hlam w hw, fun t₀ t h0 ht hout =>
    h.part_c w hw t₀ t h0 ht hout⟩
  rw [hw]; exact h.part_a (w t) hout hZ

/-- **Lemma 8 (d)** (moderate stepsizes) with `θ = θ₀`. -/
theorem lemma8_moderate (hd : Separable z γ e₁) {η lam : ℝ} (hη : 1 ≤ η) (hlam : 0 ≤ lam)
    (hcond : lam * ((η + log (η / theta0 γ η n)) / γ + η) ^ 2 ≤ theta0 γ η n / 2)
    (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ t : ℕ, (t : ℝ) ≤ 2 * ‖w 0 - ((η + log (η / theta0 γ η n)) / γ) • e₁‖ ^ 2 /
        (η * theta0 γ η n) ∧ P z η (w t) ≤ theta0 γ η n :=
  lemma8_d hd hη hlam (theta0_pos hd (by linarith)) (theta0_le_one hd η) hcond w hw

end LogReg
