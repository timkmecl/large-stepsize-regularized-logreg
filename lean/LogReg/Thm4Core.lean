/-
Section 7.4, proof of Theorem 4: the entry into the stable set, for data in `V`.

Standing hypotheses (`EntryHyp`): `η ≥ n` (so `θ₀ = γ²/16`), `0 < λ ≤ λ₀`,
`ρ ≤ γ⁴/(4096 Λ)` with `Λ = ln(1/λ)`, and `2 ln(η/θ₀) ≤ η`. With
`t₁ = 1 + (6/ρ) ln(2 + 512ρ‖w₀‖/γ⁴ + γ‖w₀‖/(12η))`, `t₁' = ⌈t₁⌉` and `A = γ³/(32ρ)`:

* `transient`: if `P(w_t) > θ₀` up to some `T* ≥ t₁'`, then (P1) holds on `[t₁', T* + 1]`
  and (P2), (P3) hold on `[t₁', T*]`.
* `entry_rank_one`: for data of rank one, `τ ≤ t₁'`.
* `entry_rank_two`: for rank `r ≥ 2`, given the conclusion of Lemma 12 and its hypotheses on
  `B`, `ρ` and `ε`, `τ ≤ t₁' + ⌊N(ℓ_* + 1)⌋`.
-/
import LogReg.Thm4Setup

open Real Set Finset Module Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

/-- `t₁ = 1 + (6/ρ) ln(2 + 512ρW/γ⁴ + γW/(12η))`, with `W = ‖w₀‖`. -/
noncomputable def entryT1 (γ η ρ W : ℝ) : ℝ :=
  1 + 6 / ρ * log (2 + 512 * ρ * W / γ ^ 4 + γ * W / (12 * η))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The standing hypotheses of the entry argument. -/
structure EntryHyp (z : Fin n → E) (γ : ℝ) (e₁ : E) (η lam : ℝ) : Prop where
  sep : Separable z γ e₁
  lam_pos : 0 < lam
  lam_le : lam ≤ lam0 γ n
  n_le_eta : (n : ℝ) ≤ η
  rho_le : η * lam ≤ γ ^ 4 / (4096 * log (1 / lam))
  log_le : 2 * log (η / theta0 γ η n) ≤ η

namespace EntryHyp

variable {z : Fin n → E} {γ : ℝ} {e₁ : E} {η lam : ℝ} (h : EntryHyp z γ e₁ η lam)
include h

lemma gamma_pos : 0 < γ := h.sep.gamma_pos
lemma gamma_le_one : γ ≤ 1 := h.sep.gamma_le_one
lemma n_pos : (0 : ℝ) < n := by exact_mod_cast h.sep.n_pos
lemma one_le_n : (1 : ℝ) ≤ n := by exact_mod_cast h.sep.n_pos
lemma one_le_eta : 1 ≤ η := h.one_le_n.trans h.n_le_eta
lemma eta_pos : 0 < η := by linarith [h.one_le_eta]

lemma lam_le_32 : lam ≤ γ ^ 2 / 32 := by
  have := h.gamma_pos; have := h.one_le_n
  exact (h.lam_le.trans (min_le_left _ _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))

lemma one_le_Lam : 1 ≤ log (1 / lam) := by
  have hl := h.lam_pos
  have hγ1 := h.gamma_le_one
  have hγ := h.gamma_pos
  have : lam ≤ 1 / 32 := h.lam_le_32.trans (by nlinarith)
  rw [le_log_iff_exp_le (by positivity)]
  have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hl]; linarith
  linarith [exp_one_lt_d9]

lemma rho_pos : 0 < η * lam := mul_pos h.eta_pos h.lam_pos

lemma rho_le' : η * lam ≤ γ ^ 4 / 4096 := by
  have hΛ := h.one_le_Lam
  have hγ := h.gamma_pos
  exact h.rho_le.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith))

lemma rho_le_half : η * lam ≤ 1 / 2 := by
  have := h.rho_le'; have := h.gamma_le_one; have := h.gamma_pos
  have : γ ^ 4 ≤ 1 := by nlinarith [pow_le_one₀ h.gamma_pos.le h.gamma_le_one (n := 4)]
  linarith

lemma eta_le_inv : η ≤ 1 / lam := by
  rw [le_div_iff₀ h.lam_pos]; linarith [h.rho_le_half]

lemma theta_eq : theta0 γ η n = γ ^ 2 / 16 := by
  rw [theta0, min_eq_left (by rw [le_div_iff₀ h.n_pos]; linarith [h.n_le_eta]), mul_one]

/-- `A = γ³/(32ρ) ≥ 128 Λ/γ`. -/
lemma A_ge : 128 * log (1 / lam) / γ ≤ γ ^ 3 / (32 * (η * lam)) := by
  have hγ := h.gamma_pos
  have hρ := h.rho_pos
  have hΛ := h.one_le_Lam
  have h1 := h.rho_le
  rw [div_le_div_iff₀ hγ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith

/-- `t ≥ t₁` gives `e^{ρt} ≥ 2 + 512ρW/γ⁴ + γW/(12η)`. -/
lemma exp_ge {W : ℝ} (hW : 0 ≤ W) {t : ℝ} (ht : entryT1 γ η (η * lam) W ≤ t) :
    2 + 512 * (η * lam) * W / γ ^ 4 + γ * W / (12 * η) ≤ exp (η * lam * t) := by
  have hρ := h.rho_pos
  have hγ := h.gamma_pos
  have hη := h.eta_pos
  set X := 2 + 512 * (η * lam) * W / γ ^ 4 + γ * W / (12 * η)
  have hX : 2 ≤ X := by
    have : 0 ≤ 512 * (η * lam) * W / γ ^ 4 := by positivity
    have : 0 ≤ γ * W / (12 * η) := by positivity
    linarith
  have hlogX : 0 ≤ log X := log_nonneg (by linarith)
  have h1 : log X ≤ η * lam * t := by
    have := mul_le_mul_of_nonneg_left ht hρ.le
    have := h.lam_pos.ne'
    have := h.eta_pos.ne'
    have h6 : η * lam * (6 / (η * lam)) = 6 := by field_simp
    have e : η * lam * entryT1 γ η (η * lam) W = η * lam + 6 * log X := by
      unfold entryT1; rw [mul_add, mul_one, ← mul_assoc, h6]
    linarith
  calc X = exp (log X) := (exp_log (by linarith)).symm
    _ ≤ exp (η * lam * t) := exp_le_exp.2 h1

/-- `(1-ρ)^t ≤ 1/X` for `t ≥ t₁`. -/
lemma pow_le_inv {W : ℝ} (hW : 0 ≤ W) {t : ℕ} (ht : entryT1 γ η (η * lam) W ≤ t) :
    (1 - η * lam) ^ t ≤ 1 / (2 + 512 * (η * lam) * W / γ ^ 4 + γ * W / (12 * η)) := by
  have h1 := one_sub_pow_le_exp (ρ := η * lam) (by linarith [h.rho_le_half]) t
  have h2 := h.exp_ge hW ht
  have hX : 0 < 2 + 512 * (η * lam) * W / γ ^ 4 + γ * W / (12 * η) := by
    have := h.rho_pos; have := h.gamma_pos; have := h.eta_pos; positivity
  rw [exp_neg] at h1
  calc (1 - η * lam) ^ t ≤ (exp (η * lam * t))⁻¹ := h1
    _ ≤ 1 / (2 + 512 * (η * lam) * W / γ ^ 4 + γ * W / (12 * η)) := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hX h2

/-! ### The transient -/

/-- **After the transient.** If `P(w_t) > θ₀` for all `t ≤ T*` with `T* ≥ t₁'`, then
(P1) holds on `[t₁', T* + 1]`, and (P2) with `A = γ³/(32ρ)` and (P3) hold on `[t₁', T*]`. -/
theorem transient {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) {Ts : ℕ}
    (hTs : ⌈entryT1 γ η (η * lam) ‖w 0‖⌉₊ ≤ Ts)
    (hout : ∀ t ≤ Ts, theta0 γ η n < P z η (w t)) :
    (∀ t, ⌈entryT1 γ η (η * lam) ‖w 0‖⌉₊ ≤ t → t ≤ Ts + 1 → ‖w t‖ ≤ 17 * η / γ) ∧
    (∀ t, ⌈entryT1 γ η (η * lam) ‖w 0‖⌉₊ ≤ t → t ≤ Ts →
      γ ^ 3 / (32 * (η * lam)) ≤ ⟪w t, e₁⟫) ∧
    (∀ t, ⌈entryT1 γ η (η * lam) ‖w 0‖⌉₊ ≤ t → t ≤ Ts →
      ‖(1 - η * lam) ^ t • w 0‖ ≤ γ * ⟪w t, e₁⟫ / 16) := by
  have hγ := h.gamma_pos
  have hγ1 := h.gamma_le_one
  have hη := h.eta_pos
  have hρ := h.rho_pos
  have hρ2 := h.rho_le_half
  have hlne := h.lam_pos.ne'
  have hηne := h.eta_pos.ne'
  set W := ‖w 0‖ with hW
  have hW0 : 0 ≤ W := norm_nonneg _
  set t1 := entryT1 γ η (η * lam) W with ht1
  set X := 2 + 512 * (η * lam) * W / γ ^ 4 + γ * W / (12 * η) with hX
  have hX2 : 2 ≤ X := by
    have : 0 ≤ 512 * (η * lam) * W / γ ^ 4 := by positivity
    have : 0 ≤ γ * W / (12 * η) := by positivity
    linarith
  have hlogX : 0 ≤ log X := log_nonneg (by linarith)
  have ht1c : t1 ≤ ⌈t1⌉₊ := Nat.le_ceil t1
  have hθ := h.theta_eq
  -- (P1), from Lemma 8 (b)–(c)
  have hP1 : ∀ t, ⌈t1⌉₊ ≤ t → t ≤ Ts + 1 → ‖w t‖ ≤ 17 * η / γ := by
    obtain ⟨-, ⟨T0, hT0, hor, -, -⟩, hc⟩ :=
      lemma8_large h.sep h.one_le_eta h.lam_pos hρ2 h.log_le w hw
    have hT0t1 : (T0 : ℝ) ≤ t1 := by
      refine hT0.trans ?_
      rw [ht1, entryT1]
      have : max 0 (log (γ * W / (12 * η))) ≤ log X := by
        apply max_le hlogX
        rcases (show (0 : ℝ) ≤ γ * W / (12 * η) by positivity).eq_or_lt with h0 | h0
        · rw [← h0, log_zero]; exact hlogX
        · apply log_le_log h0
          have : 0 ≤ 512 * (η * lam) * W / γ ^ 4 := by positivity
          linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 6 / (η * lam))
      linarith
    have hT0le : T0 ≤ ⌈t1⌉₊ := by exact_mod_cast hT0t1.trans ht1c
    have hZ : ‖w T0 - (2 * η / γ) • e₁‖ ^ 2 ≤ 196 * η ^ 2 / γ ^ 2 := by
      rcases hor with h1 | h1
      · exact h1
      · exact absurd h1 (not_le.2 (hout T0 (by omega)))
    intro t ht1' ht2
    exact (hc T0 t hZ (by omega) fun s hs1 hs2 => hout s (by omega)).2
  -- (P2): `a_t ≥ (1-ρ)^t a₀ + (γθ₀/ρ)(1 - (1-ρ)^t)`
  set g : Traj E n := ⟨z, e₁, γ, η, lam, w, h.sep, hw, h.lam_pos.le, hη⟩ with hg
  have hlow : ∀ t ≤ Ts + 1, (1 - η * lam) ^ t * ⟪w 0, e₁⟫ +
      γ * (γ ^ 2 / 16) / (η * lam) * (1 - (1 - η * lam) ^ t) ≤ ⟪w t, e₁⟫ := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have hst := g.a_step t
      have hP : γ ^ 2 / 16 < g.Pt t := by
        rw [← g.Pt_eq, ← hθ]; exact hout t (by omega)
      have h1ρ : 0 ≤ 1 - η * lam := by linarith
      have h1 := mul_le_mul_of_nonneg_left ih h1ρ
      have h2 : γ * (γ ^ 2 / 16) ≤ γ * g.Pt t := mul_le_mul_of_nonneg_left hP.le hγ.le
      have e : (1 - η * lam) ^ (t + 1) * ⟪w 0, e₁⟫ +
          γ * (γ ^ 2 / 16) / (η * lam) * (1 - (1 - η * lam) ^ (t + 1)) =
          (1 - η * lam) * ((1 - η * lam) ^ t * ⟪w 0, e₁⟫ +
            γ * (γ ^ 2 / 16) / (η * lam) * (1 - (1 - η * lam) ^ t)) + γ * (γ ^ 2 / 16) := by
        have hc : γ * (γ ^ 2 / 16) / (η * lam) * (η * lam) = γ * (γ ^ 2 / 16) :=
          div_mul_cancel₀ _ hρ.ne'
        linear_combination hc
      rw [e]
      change (1 - η * lam) * ⟪w t, e₁⟫ + γ * g.Pt t ≤ ⟪w (t + 1), e₁⟫ at hst
      linarith
  have hpow : ∀ t : ℕ, ⌈t1⌉₊ ≤ t → (1 - η * lam) ^ t ≤ 1 / X := fun t ht =>
    h.pow_le_inv hW0 (ht1c.trans (by exact_mod_cast ht))
  have hpow0 : ∀ t : ℕ, 0 ≤ (1 - η * lam) ^ t := fun t => pow_nonneg (by linarith) t
  have hA : ∀ t, ⌈t1⌉₊ ≤ t → t ≤ Ts → γ ^ 3 / (32 * (η * lam)) ≤ ⟪w t, e₁⟫ := by
    intro t ht1' ht2
    have h1 := hlow t (by omega)
    have ha0 : -W ≤ ⟪w 0, e₁⟫ := by
      have := abs_real_inner_le_norm (w 0) e₁
      rw [h.sep.e₁_norm, mul_one] at this
      linarith [neg_abs_le ⟪w 0, e₁⟫]
    have hp := hpow t ht1'
    have hp0 := hpow0 t
    -- `(1-ρ)^t (γθ/ρ + W) ≤ (γθ/ρ + W)/X ≤ γθ/(2ρ)`
    have hXge : 2 + 32 * (η * lam) * W / γ ^ 3 ≤ X := by
      have : 32 * (η * lam) * W / γ ^ 3 ≤ 512 * (η * lam) * W / γ ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h0 : 0 ≤ η * lam * W := by positivity
        have h34 : γ ^ 4 ≤ γ ^ 3 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
        have h3 : 0 ≤ γ ^ 3 := by positivity
        have := mul_le_mul_of_nonneg_left h34 (by positivity : (0 : ℝ) ≤ 32 * (η * lam * W))
        have := mul_le_mul_of_nonneg_right (by norm_num : (32 : ℝ) ≤ 512)
          (mul_nonneg h0 h3)
        nlinarith
      have : 0 ≤ γ * W / (12 * η) := by positivity
      linarith
    have hkey : (γ * (γ ^ 2 / 16) / (η * lam) + W) / X ≤ γ ^ 3 / (32 * (η * lam)) := by
      rw [div_le_iff₀ (by linarith)]
      have e : γ ^ 3 / (32 * (η * lam)) * (2 + 32 * (η * lam) * W / γ ^ 3) =
          γ * (γ ^ 2 / 16) / (η * lam) + W := by field_simp; ring
      have := mul_le_mul_of_nonneg_left hXge (by positivity : (0 : ℝ) ≤ γ ^ 3 / (32 * (η * lam)))
      linarith
    have h2 : (1 - η * lam) ^ t * (γ * (γ ^ 2 / 16) / (η * lam) + W) ≤
        (γ * (γ ^ 2 / 16) / (η * lam) + W) / X := by
      calc (1 - η * lam) ^ t * (γ * (γ ^ 2 / 16) / (η * lam) + W)
          ≤ 1 / X * (γ * (γ ^ 2 / 16) / (η * lam) + W) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
        _ = (γ * (γ ^ 2 / 16) / (η * lam) + W) / X := by ring
    have e2 : γ * (γ ^ 2 / 16) / (η * lam) = 2 * (γ ^ 3 / (32 * (η * lam))) := by
      field_simp; ring
    nlinarith
  refine ⟨hP1, hA, fun t ht1' ht2 => ?_⟩
  -- (P3): `‖E_t‖ ≤ W/X ≤ γ⁴/(512ρ) = γA/16 ≤ γ a_t/16`
  have hp := hpow t ht1'
  have h1 : ‖(1 - η * lam) ^ t • w 0‖ = (1 - η * lam) ^ t * W := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpow0 t)]
  have h2 : (1 - η * lam) ^ t * W ≤ W / X := by
    calc (1 - η * lam) ^ t * W ≤ 1 / X * W := mul_le_mul_of_nonneg_right hp hW0
      _ = W / X := by ring
  have h3 : W / X ≤ γ ^ 4 / (512 * (η * lam)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have : 512 * (η * lam) * W / γ ^ 4 ≤ X := by
      have : 0 ≤ γ * W / (12 * η) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h4 := hA t ht1' ht2
  have e : γ ^ 4 / (512 * (η * lam)) = γ * (γ ^ 3 / (32 * (η * lam))) / 16 := by
    field_simp; ring
  have h5 : γ * (γ ^ 3 / (32 * (η * lam))) / 16 ≤ γ * ⟪w t, e₁⟫ / 16 := by
    have := mul_le_mul_of_nonneg_left h4 hγ.le; linarith
  rw [h1]; linarith

/-! ### Rank one -/

/-- **Rank one.** For data of rank one, with `e₁` and `w₀` in the span, GD enters the
stable set by time `t₁'`. -/
theorem entry_rank_one {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z η lam (w t))
    (hr : finrank ℝ (dataSpan z) = 1) (he : e₁ ∈ dataSpan z) (hw0 : w 0 ∈ dataSpan z) :
    ∃ τ : ℕ, τ ≤ ⌈entryT1 γ η (η * lam) ‖w 0‖⌉₊ ∧ P z η (w τ) ≤ theta0 γ η n := by
  by_contra hcon
  push Not at hcon
  set t1' := ⌈entryT1 γ η (η * lam) ‖w 0‖⌉₊
  have hout : ∀ t ≤ t1', theta0 γ η n < P z η (w t) := fun t ht => hcon t ht
  obtain ⟨-, hA, -⟩ := h.transient hw le_rfl hout
  have hγ := h.gamma_pos
  have hρ := h.rho_pos
  have hlam := h.lam_pos
  have hΛ := h.one_le_Lam
  set g : Traj E n := ⟨z, e₁, γ, η, lam, w, h.sep, hw, h.lam_pos.le, h.eta_pos⟩
  -- `V = span{e₁}`
  have hne : e₁ ≠ 0 := by
    intro h0; have := h.sep.e₁_norm; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hVe : dataSpan z = Submodule.span ℝ {e₁} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 he
    · rw [finrank_span_singleton hne, hr]
  have hwV : w t1' ∈ Submodule.span ℝ {e₁} := hVe ▸ g.w_mem_V hw0 t1'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hwV
  have hca : ⟪w t1', e₁⟫ = c := by
    rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, h.sep.e₁_norm]; ring
  have hcA := hA t1' le_rfl le_rfl
  rw [hca] at hcA
  have hAΛ : 128 * log (1 / lam) ≤ γ * (γ ^ 3 / (32 * (η * lam))) := by
    have := h.A_ge
    rw [div_le_iff₀ hγ] at this
    linarith
  -- every margin is at least `γ A ≥ 128 Λ`
  have hm : ∀ i, 128 * log (1 / lam) ≤ ⟪z i, w t1'⟫ := by
    intro i
    rw [← hc, real_inner_smul_right]
    have h1 := h.sep.sep i
    have hc0 : 0 ≤ c := le_trans (by positivity) hcA
    have := mul_le_mul_of_nonneg_left h1 hc0
    have := mul_le_mul_of_nonneg_left hcA hγ.le
    nlinarith
  have hP := P_le_of_margins h.sep.n_pos h.eta_pos.le hm
  -- `η e^{-128Λ} ≤ η e^{-2Λ} = ηλ² ≤ λ < θ₀`
  have h1 : exp (-(128 * log (1 / lam))) ≤ exp (-(2 * log (1 / lam))) :=
    exp_le_exp.2 (by linarith)
  have h2 : exp (-(2 * log (1 / lam))) = lam ^ 2 := by
    rw [exp_neg, ← log_rpow (by positivity), exp_log (by positivity)]
    rw [show (1 / lam) ^ (2 : ℝ) = (1 / lam) ^ (2 : ℕ) by norm_cast]
    field_simp
  have h3 : η * lam ^ 2 ≤ lam := by
    have := h.rho_le_half
    nlinarith
  have h4 := h.lam_le_32
  have h5 : theta0 γ η n = γ ^ 2 / 16 := h.theta_eq
  have := hout t1' le_rfl
  have : η * exp (-(128 * log (1 / lam))) ≤ η * lam ^ 2 := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left h1 h.eta_pos.le
  have : 0 < γ ^ 2 := by positivity
  linarith

/-! ### Rank at least two -/

/-- **Rank at least two.** Given the conclusion of Lemma 12 (`H`, for the constants
`C_b, B₀, ε_*`) and its hypotheses on `B`, `ρ` and `ε`, GD enters the stable set by time
`t₁' + ⌊N(ℓ_* + 1)⌋`, with `N = 1 + (280n/γ²) ln(17η/(γA))`, `A = γ³/(32ρ)`,
`ℓ_* = C_b (1 + ln B)^{r-2}`. -/
theorem entry_rank_two {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z η lam (w t))
    (hr : 2 ≤ finrank ℝ (dataSpan z)) (hw0 : w 0 ∈ dataSpan z)
    {Cb B0 εs : ℝ}
    (H : ∀ (g : Traj E n), g.z = z → g.γ = γ → 2 ≤ g.r → B0 ≤ g.B →
      g.ρ * (1 + log g.B) ^ (max 1 (g.r - 3)) ≤ εs →
      g.ρ * (Cb * (1 + log g.B) ^ (g.r - 2)) ≤ γ ^ 2 / (272 * n) →
      ∀ (T ta tb : ℕ) (A : ℝ), g.L12 T ta tb A →
      ((tb - ta : ℕ) : ℝ) ≤ (1 + 280 * n / γ ^ 2 * log (17 * g.η / (γ * A))) *
        (Cb * (1 + log g.B) ^ (g.r - 2) + 1))
    (hB0 : B0 ≤ η / n) (hBn : (n : ℝ) ≤ η / n) (hBe : exp 1 ≤ η / n)
    (hB6 : 1 / (η / n) ^ 6 ≤ γ ^ 2 / 32) (hρ272 : η * lam ≤ γ ^ 2 / (272 * n))
    (hε : η * lam * (Cb * (1 + log (η / n)) ^ (finrank ℝ (dataSpan z) - 2)) ≤ γ ^ 2 / (272 * n))
    (hεs : η * lam * (1 + log (η / n)) ^ (max 1 (finrank ℝ (dataSpan z) - 3)) ≤ εs) :
    ∃ τ : ℕ, τ ≤ ⌈entryT1 γ η (η * lam) ‖w 0‖⌉₊ +
      ⌊(1 + 280 * n / γ ^ 2 * log (17 * η / (γ * (γ ^ 3 / (32 * (η * lam)))))) *
        (Cb * (1 + log (η / n)) ^ (finrank ℝ (dataSpan z) - 2) + 1)⌋₊ ∧
      P z η (w τ) ≤ theta0 γ η n := by
  by_contra hcon
  push Not at hcon
  set t1' := ⌈entryT1 γ η (η * lam) ‖w 0‖⌉₊ with ht1'
  set K := ⌊(1 + 280 * n / γ ^ 2 * log (17 * η / (γ * (γ ^ 3 / (32 * (η * lam)))))) *
        (Cb * (1 + log (η / n)) ^ (finrank ℝ (dataSpan z) - 2) + 1)⌋₊ with hK
  have hout : ∀ t ≤ t1' + K, theta0 γ η n < P z η (w t) := fun t ht => hcon t ht
  obtain ⟨hP1, hP2, hP3⟩ := h.transient hw (Nat.le_add_right _ _) hout
  set g : Traj E n := ⟨z, e₁, γ, η, lam, w, h.sep, hw, h.lam_pos.le, h.eta_pos⟩ with hg
  have hγ := h.gamma_pos
  have hθ := h.theta_eq
  -- `A ≥ 128 ln B/γ`, since `ln B ≤ Λ`
  have hlogB : log (η / n) ≤ log (1 / lam) := by
    apply log_le_log (by have := h.eta_pos; have := h.n_pos; positivity)
    refine le_trans ?_ h.eta_le_inv
    exact div_le_self h.eta_pos.le h.one_le_n
  have hA : 128 * log (η / n) / γ ≤ γ ^ 3 / (32 * (η * lam)) :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hγ.le) h.A_ge
  have hL : g.L12 (t1' + K + 1) t1' (t1' + K + 1) (γ ^ 3 / (32 * (η * lam))) :=
    { B_ge_n := hBn
      B_ge_e := hBe
      B6 := hB6
      rho_le := hρ272
      A_ge := hA
      outside := fun t ht => by
        rw [← g.Pt_eq, ← hθ]; exact hout t (by omega)
      ta_lt := by omega
      tb_le := le_rfl
      P1 := fun t h1 h2 => hP1 t h1 h2
      P2 := fun t h1 h2 => hP2 t h1 (by omega)
      P3 := fun t h1 h2 => hP3 t h1 (by omega)
      w0_mem := hw0 }
  have hlen := H g rfl rfl hr hB0 hεs hε _ _ _ _ hL
  have hcast : ((t1' + K + 1 - t1' : ℕ) : ℝ) = K + 1 := by
    rw [show t1' + K + 1 - t1' = K + 1 by omega]; push_cast; ring
  rw [hcast] at hlen
  have := Nat.lt_floor_add_one ((1 + 280 * n / γ ^ 2 *
    log (17 * η / (γ * (γ ^ 3 / (32 * (η * lam)))))) *
      (Cb * (1 + log (η / n)) ^ (finrank ℝ (dataSpan z) - 2) + 1))
  rw [← hK] at this
  have hlen' : (K : ℝ) + 1 ≤ (1 + 280 * n / γ ^ 2 *
      log (17 * η / (γ * (γ ^ 3 / (32 * (η * lam)))))) *
        (Cb * (1 + log (η / n)) ^ (finrank ℝ (dataSpan z) - 2) + 1) := hlen
  linarith

end EntryHyp

end LogReg
