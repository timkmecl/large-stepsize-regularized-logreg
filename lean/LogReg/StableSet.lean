/-
Lemma 6 of the paper (the stable set), parts (i) and (ii).
-/
import LogReg.Setup

open Real Set Finset Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

/-! ### Real-number helpers -/

lemma exp_two_mul_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1 / 256) : exp (2 * c) ≤ 1 + 3 * c := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · have := exp_bound_div_one_sub_of_interval' (x := 2 * c) (by linarith) (by linarith)
    refine this.le.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith

lemma exp_le_two {x : ℝ} (h1 : x ≤ 1 / 2) : exp x ≤ 2 := by
  rcases le_or_gt x 0 with h | h
  · linarith [exp_le_one_iff.2 h]
  · have := exp_bound_div_one_sub_of_interval' h (by linarith)
    refine this.le.trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith

lemma rpow_le_exp_of_mul_log_le {x ρ a : ℝ} (hx : 0 < x) (h : ρ * log x ≤ a) :
    x ^ ρ ≤ exp a := by
  rw [rpow_def_of_pos hx, mul_comm]; exact exp_le_exp.2 h

lemma rpow_one_sub_eq {g ρ : ℝ} (hg : 0 < g) : g ^ (1 - ρ) = g * (1 / g) ^ ρ := by
  rw [rpow_sub hg, rpow_one, one_div, inv_rpow hg.le, div_eq_mul_inv]

/-- Jensen's inequality for the concave map `x ↦ x^p`, `0 ≤ p ≤ 1`. -/
lemma mean_rpow_le {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (1 / n : ℝ) * ∑ i, a i ^ p ≤ ((1 / n : ℝ) * ∑ i, a i) ^ p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := (concaveOn_rpow h0 h1).le_map_sum (t := Finset.univ) (w := fun _ => (1 / n : ℝ))
    (p := a) (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => ha i)
  simpa [smul_eq_mul, Finset.mul_sum] using this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {z : Fin n → E}

/-! ### The core argument, with abstract `c` and `θ = θ₀` -/

section core

variable {γ : ℝ} {e₁ : E} {η lam c θ : ℝ}

/-- Hypotheses of Lemma 6, with `ρ = η λ`, `c` and `θ = θ₀` abstract. -/
structure StableHyp (z : Fin n → E) (γ : ℝ) (e₁ : E) (η lam c θ : ℝ) : Prop where
  sep : Separable z γ e₁
  one_le_eta : 1 ≤ η
  lam_nonneg : 0 ≤ lam
  theta_eq : θ = theta0 γ η n
  K1 : η * lam * log (2 * η / θ) ≤ 2 * c
  K2 : c ≤ γ ^ 2 * θ / 16
  K4 : η * lam * log (16 / γ ^ 2) ≤ log 2

namespace StableHyp

variable (h : StableHyp z γ e₁ η lam c θ)
include h

lemma eta_pos : 0 < η := lt_of_lt_of_le one_pos h.one_le_eta
lemma gamma_pos : 0 < γ := h.sep.gamma_pos
lemma gamma_le_one : γ ≤ 1 := h.sep.gamma_le_one
lemma n_pos' : (0 : ℝ) < n := by exact_mod_cast h.sep.n_pos

lemma theta_pos : 0 < θ := by
  rw [h.theta_eq]; unfold theta0
  have := h.gamma_pos; have := h.eta_pos; have := h.n_pos'
  have : 0 < min 1 (η / n) := lt_min one_pos (by positivity)
  positivity

lemma theta_le : θ ≤ γ ^ 2 / 16 := by
  rw [h.theta_eq]; unfold theta0
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

lemma theta_le' : θ ≤ 1 / 16 := by
  have := h.theta_le; have := h.gamma_le_one; have := h.gamma_pos
  nlinarith

lemma n_theta_le : n * θ / η ≤ γ ^ 2 / 16 := by
  rw [h.theta_eq]; unfold theta0
  have := h.eta_pos; have := h.n_pos'
  rw [div_le_iff₀ h.eta_pos]
  have hm : min 1 (η / n) ≤ η / n := min_le_right _ _
  have : (n : ℝ) * min 1 (η / n) ≤ η := by
    calc (n : ℝ) * min 1 (η / n) ≤ n * (η / n) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = η := by field_simp
  have hg : 0 ≤ γ ^ 2 / 16 := by positivity
  nlinarith

lemma rho_nonneg : 0 ≤ η * lam := mul_nonneg h.eta_pos.le h.lam_nonneg

lemma rho_le : η * lam ≤ 1 / 4 := by
  have hγ := h.gamma_pos; have hγ1 := h.gamma_le_one
  have h16 : log 16 ≤ log (16 / γ ^ 2) := by
    apply log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hl16 : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have := mul_le_mul_of_nonneg_left h16 h.rho_nonneg
  nlinarith [h.K4]

lemma rho_le_one : η * lam ≤ 1 := by linarith [h.rho_le]

lemma two_eta_div_theta_ge : 1 ≤ 2 * η / θ := by
  rw [le_div_iff₀ h.theta_pos]; linarith [h.theta_le', h.one_le_eta]

lemma c_nonneg : 0 ≤ c := by
  have : 0 ≤ η * lam * log (2 * η / θ) :=
    mul_nonneg h.rho_nonneg (log_nonneg h.two_eta_div_theta_ge)
  linarith [h.K1]

lemma c_le : c ≤ 1 / 256 := by
  have := h.K2; have := h.theta_le'; have := h.gamma_le_one; have := h.gamma_pos
  have : γ ^ 2 ≤ 1 := by nlinarith
  have : γ ^ 2 * θ ≤ 1 / 16 := by nlinarith [h.theta_pos]
  linarith

/-- `(2η/θ₀)^ρ ≤ e^{2c} ≤ 1 + 3c`, from (K1). -/
lemma pow_two_eta_le_exp : (2 * η / θ) ^ (η * lam) ≤ exp (2 * c) :=
  rpow_le_exp_of_mul_log_le (a := 2 * c) (by linarith [h.two_eta_div_theta_ge]) h.K1

lemma pow_two_eta_le : (2 * η / θ) ^ (η * lam) ≤ 1 + 3 * c :=
  h.pow_two_eta_le_exp.trans (exp_two_mul_le h.c_nonneg h.c_le)

/-- `(16/γ²)^ρ ≤ 2`, from (K4). -/
lemma pow_sixteen_le : (16 / γ ^ 2) ^ (η * lam) ≤ 2 := by
  have hγ := h.gamma_pos
  have := rpow_le_exp_of_mul_log_le (x := 16 / γ ^ 2) (ρ := η * lam) (a := log 2)
    (by positivity) h.K4
  rwa [exp_log (by norm_num)] at this

/-! #### Positivity of margins in the stable set -/

variable {w : E}

lemma sig_le_of_stable (hw : P z η w ≤ θ) (k : Fin n) : sig ⟪z k, w⟫ ≤ γ ^ 2 / 16 := by
  refine (sig_le_nP h.sep.n_pos h.eta_pos w k).trans ?_
  refine le_trans ?_ h.n_theta_le
  have := h.eta_pos; have := h.n_pos'
  apply div_le_div_of_nonneg_right _ h.eta_pos.le
  exact mul_le_mul_of_nonneg_left hw (by positivity)

lemma margin_pos (hw : P z η w ≤ θ) (k : Fin n) : 0 < ⟪z k, w⟫ := by
  apply pos_of_sig_lt_half
  have := h.sig_le_of_stable hw k; have := h.gamma_le_one; have := h.gamma_pos
  nlinarith

/-! #### Effect of the shrinkage `w ↦ (1-ρ)w` -/

omit h in
lemma inner_shrink (k : Fin n) : ⟪z k, (1 - η * lam) • w⟫ = (1 - η * lam) * ⟪z k, w⟫ :=
  real_inner_smul_right _ _ _

lemma sig_le_sig_shrink (hw : P z η w ≤ θ) (k : Fin n) :
    sig ⟪z k, w⟫ ≤ sig ((1 - η * lam) * ⟪z k, w⟫) := by
  apply sig_anti
  have := h.margin_pos hw k; have := h.rho_nonneg
  nlinarith

lemma sig_shrink_le_pow (k : Fin n) :
    sig ((1 - η * lam) * ⟪z k, w⟫) ≤ sig ⟪z k, w⟫ ^ (1 - η * lam) :=
  sig_shrink_le _ h.rho_nonneg h.rho_le_one

lemma sig_shrink_le_gamma (hw : P z η w ≤ θ) (k : Fin n) :
    sig ((1 - η * lam) * ⟪z k, w⟫) ≤ γ ^ 2 / 8 := by
  have hγ := h.gamma_pos
  refine (h.sig_shrink_le_pow k).trans ?_
  have h1 : sig ⟪z k, w⟫ ^ (1 - η * lam) ≤ (γ ^ 2 / 16) ^ (1 - η * lam) :=
    rpow_le_rpow (sig_pos _).le (h.sig_le_of_stable hw k) (by linarith [h.rho_le_one])
  refine h1.trans ?_
  rw [rpow_one_sub_eq (by positivity), one_div_div]
  have := h.pow_sixteen_le
  have : 0 ≤ γ ^ 2 / 16 := by positivity
  nlinarith

/-- `P ≤ P'` and `P' ≤ η G^{1-ρ}`, where `P' = P((1-ρ)w)` ((5) in the paper, with Jensen). -/
lemma P_shrink (hw : P z η w ≤ θ) :
    P z η w ≤ P z η ((1 - η * lam) • w) ∧
      P z η ((1 - η * lam) • w) ≤ η * G z w ^ (1 - η * lam) := by
  have hη := h.eta_pos
  constructor
  · rw [P_eq_sum, P_eq_sum]
    apply mul_le_mul_of_nonneg_left _ (by have := h.n_pos'; positivity)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [inner_shrink]
    exact h.sig_le_sig_shrink hw k
  · unfold P
    apply mul_le_mul_of_nonneg_left _ hη.le
    unfold G
    have hJ := mean_rpow_le h.sep.n_pos (fun i => sig ⟪z i, w⟫) (fun i => (sig_pos _).le)
      (p := 1 - η * lam) (by linarith [h.rho_le_one]) (by linarith [h.rho_nonneg])
    refine le_trans ?_ hJ
    apply mul_le_mul_of_nonneg_left _ (by have := h.n_pos'; positivity)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [inner_shrink]
    exact h.sig_shrink_le_pow k

/-! #### Bounds on `Q = η G^{1-ρ}` -/

lemma Q_eq (w : E) : η * G z w ^ (1 - η * lam) = P z η w * (η / P z η w) ^ (η * lam) := by
  have hG := G_pos (z := z) h.sep.n_pos w
  have hη := h.eta_pos
  rw [rpow_one_sub_eq hG]
  unfold P
  rw [show η / (η * G z w) = 1 / G z w by field_simp]
  ring

lemma Q_le_of_ge (hw2 : θ / 2 ≤ P z η w) :
    η * G z w ^ (1 - η * lam) ≤ (1 + 3 * c) * P z η w := by
  have hP := P_pos (z := z) h.sep.n_pos h.eta_pos w
  have hθ := h.theta_pos
  rw [h.Q_eq w, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hP.le
  refine le_trans ?_ h.pow_two_eta_le
  apply rpow_le_rpow (by have := h.eta_pos; positivity) _ h.rho_nonneg
  rw [div_le_div_iff₀ hP hθ]
  have := h.eta_pos
  nlinarith

lemma Q_le_of_le (hw2 : P z η w ≤ θ / 2) :
    η * G z w ^ (1 - η * lam) ≤ θ / 2 * (1 + 3 * c) := by
  have hθ := h.theta_pos; have hη := h.eta_pos
  have hG := G_pos (z := z) h.sep.n_pos w
  have hGle : G z w ≤ θ / (2 * η) := by
    rw [le_div_iff₀ (by positivity)]; unfold P at hw2; linarith
  have h1 : G z w ^ (1 - η * lam) ≤ (θ / (2 * η)) ^ (1 - η * lam) :=
    rpow_le_rpow hG.le hGle (by linarith [h.rho_le_one])
  have h2 : η * (θ / (2 * η)) ^ (1 - η * lam) = θ / 2 * (2 * η / θ) ^ (η * lam) := by
    rw [rpow_one_sub_eq (by positivity), one_div_div]; field_simp
  calc η * G z w ^ (1 - η * lam) ≤ η * (θ / (2 * η)) ^ (1 - η * lam) :=
        mul_le_mul_of_nonneg_left h1 hη.le
    _ = θ / 2 * (2 * η / θ) ^ (η * lam) := h2
    _ ≤ θ / 2 * (1 + 3 * c) := mul_le_mul_of_nonneg_left h.pow_two_eta_le (by positivity)

lemma Q_le_of_stable (hw : P z η w ≤ θ) :
    η * G z w ^ (1 - η * lam) ≤ θ * exp (2 * c) := by
  have hθ := h.theta_pos; have hη := h.eta_pos
  have hG := G_pos (z := z) h.sep.n_pos w
  have hGle : G z w ≤ θ / η := by
    rw [le_div_iff₀ hη]; unfold P at hw; linarith
  have h1 : G z w ^ (1 - η * lam) ≤ (θ / η) ^ (1 - η * lam) :=
    rpow_le_rpow hG.le hGle (by linarith [h.rho_le_one])
  have h2 : η * (θ / η) ^ (1 - η * lam) = θ * (η / θ) ^ (η * lam) := by
    rw [rpow_one_sub_eq (by positivity), one_div_div]; field_simp
  have h3 : (η / θ) ^ (η * lam) ≤ (2 * η / θ) ^ (η * lam) :=
    rpow_le_rpow (by positivity) (by rw [div_le_div_iff_of_pos_right hθ]; linarith)
      h.rho_nonneg
  calc η * G z w ^ (1 - η * lam) ≤ η * (θ / η) ^ (1 - η * lam) :=
        mul_le_mul_of_nonneg_left h1 hη.le
    _ = θ * (η / θ) ^ (η * lam) := h2
    _ ≤ θ * exp (2 * c) :=
        mul_le_mul_of_nonneg_left (h3.trans h.pow_two_eta_le_exp) hθ.le

/-! #### Inequality (6) of the paper -/

lemma star (hw : P z η w ≤ θ) :
    P z η (gdStep z η lam w) ≤
      P z η ((1 - η * lam) • w) - γ ^ 2 * P z η w ^ 2
        + (P z η ((1 - η * lam) • w) - P z η w) * P z η w
        + γ ^ 2 / 8 * P z η w * P z η ((1 - η * lam) • w)
        + exp 1 / 2 * P z η w ^ 2 * P z η ((1 - η * lam) • w) := by
  have hη := h.eta_pos
  have hn' := h.n_pos'
  set ρ := η * lam with hρ
  set Pw := P z η w with hPw
  set Pp := P z η ((1 - ρ) • w) with hPp
  set a : Fin n → ℝ := fun k => sig ⟪z k, w⟫ with ha
  set b : Fin n → ℝ := fun k => sig ((1 - ρ) * ⟪z k, w⟫) with hb
  set ε : Fin n → ℝ := fun k => ⟪z k, v z η w⟫ with hε
  have hvP : ‖v z η w‖ ≤ Pw := norm_v_le h.sep.norm_le hη.le w
  have hεP : ∀ k, |ε k| ≤ Pw := fun k => (abs_inner_z_le h.sep.norm_le k _).trans hvP
  have hP0 : 0 < Pw := P_pos h.sep.n_pos hη w
  have hP1 : Pw ≤ 1 / 16 := hw.trans h.theta_le'
  -- termwise bound
  have hterm : ∀ k, sig ⟪z k, gdStep z η lam w⟫ ≤
      b k - a k * ε k + Pw * b k - Pw * a k + γ ^ 2 / 8 * Pw * b k
        + exp 1 / 2 * Pw ^ 2 * b k := by
    intro k
    rw [inner_gdStep]
    have hε1 : |ε k| ≤ 1 := (hεP k).trans (by linarith)
    have hT := sig_taylor ((1 - η * lam) * ⟪z k, w⟫) hε1
    have hab : a k ≤ b k := h.sig_le_sig_shrink hw k
    have hbγ : b k ≤ γ ^ 2 / 8 := h.sig_shrink_le_gamma hw k
    have ha0 : 0 < a k := sig_pos _
    have hb0 : 0 < b k := sig_pos _
    have hεabs := abs_le.1 (hεP k)
    have hsq : ε k ^ 2 ≤ Pw ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hεP k) 2
    have e1 : -(b k - a k) * ε k ≤ (b k - a k) * Pw := by nlinarith
    have e2 : b k * b k * ε k ≤ b k * (γ ^ 2 / 8) * Pw := by
      have : b k * ε k ≤ b k * Pw := mul_le_mul_of_nonneg_left hεabs.2 hb0.le
      have : b k * b k * ε k ≤ b k * b k * Pw := by nlinarith
      have : b k * b k * Pw ≤ b k * (γ ^ 2 / 8) * Pw := by
        apply mul_le_mul_of_nonneg_right _ hP0.le
        exact mul_le_mul_of_nonneg_left hbγ hb0.le
      linarith
    have e3 : exp 1 / 2 * b k * ε k ^ 2 ≤ exp 1 / 2 * Pw ^ 2 * b k := by
      have : 0 ≤ exp 1 / 2 * b k := by positivity
      nlinarith
    simp only [hb, ha, hε] at *
    nlinarith
  -- sum the termwise bounds
  have hsum : P z η (gdStep z η lam w) ≤ η / n * ∑ k, (b k - a k * ε k + Pw * b k - Pw * a k
      + γ ^ 2 / 8 * Pw * b k + exp 1 / 2 * Pw ^ 2 * b k) := by
    rw [P_eq_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
  have hPa : η / n * ∑ k, a k = Pw := by rw [hPw, P_eq_sum]
  have hPb : η / n * ∑ k, b k = Pp := by
    rw [hPp, P_eq_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right]
  have hPe : η / n * ∑ k, a k * ε k = ‖v z η w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_v]
  have hv2 := sq_le_norm_v_sq h.gamma_pos.le h.sep.e₁_norm h.sep.sep hη.le h.sep.n_pos w
  have hexpand : η / n * ∑ k, (b k - a k * ε k + Pw * b k - Pw * a k
      + γ ^ 2 / 8 * Pw * b k + exp 1 / 2 * Pw ^ 2 * b k) =
      η / n * ∑ k, b k - η / n * ∑ k, a k * ε k + Pw * (η / n * ∑ k, b k)
        - Pw * (η / n * ∑ k, a k) + γ ^ 2 / 8 * Pw * (η / n * ∑ k, b k)
        + exp 1 / 2 * Pw ^ 2 * (η / n * ∑ k, b k) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hexpand, hPa, hPb, hPe] at hsum
  linarith

/-! #### Lemma 6 (i): invariance -/

theorem invariant (hw : P z η w ≤ θ) : P z η (gdStep z η lam w) ≤ θ := by
  have hS := h.star hw
  obtain ⟨hPP', hP'Q⟩ := h.P_shrink hw
  set Pw := P z η w with hPw
  set Pp := P z η ((1 - η * lam) • w) with hPp
  have hP0 : 0 < Pw := P_pos h.sep.n_pos h.eta_pos w
  have hγ := h.gamma_pos; have hγ1 := h.gamma_le_one
  have hθ := h.theta_pos; have hθγ := h.theta_le
  have hc0 := h.c_nonneg; have hc1 := h.c_le; have hK2 := h.K2
  have he : exp 1 ≤ 3 := by have := exp_one_lt_d9; linarith
  have he0 : 0 < exp 1 := exp_pos 1
  have hPγ : Pw ≤ γ ^ 2 / 16 := hw.trans hθγ
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  -- coefficient of P' in (6)
  set Y := 1 + Pw + γ ^ 2 / 8 * Pw + exp 1 / 2 * Pw ^ 2 with hY
  have hY0 : 0 < Y := by positivity
  have hS' : P z η (gdStep z η lam w) ≤ Pp * Y - γ ^ 2 * Pw ^ 2 - Pw ^ 2 := by
    rw [hY]; nlinarith
  rcases le_or_gt (θ / 2) Pw with hcase | hcase
  · -- Case P ≥ θ₀/2: P(w⁺) ≤ P.
    have hQ := h.Q_le_of_ge hcase
    have hPp : Pp ≤ (1 + 3 * c) * Pw := hP'Q.trans hQ
    have h1 : Pp * Y ≤ (1 + 3 * c) * Pw * Y := mul_le_mul_of_nonneg_right hPp hY0.le
    -- bracket: γ²P/8 + eP²/2 + 3cY - γ²P ≤ 0
    have hP2 : Pw ^ 2 ≤ γ ^ 2 / 16 * Pw := by nlinarith
    have hY1 : Y ≤ 11 / 10 := by
      rw [hY]
      have : γ ^ 2 / 8 * Pw ≤ 1 / 8 * (1 / 16) := by
        apply mul_le_mul (by linarith) (by nlinarith) hP0.le (by norm_num)
      have : exp 1 / 2 * Pw ^ 2 ≤ 3 / 2 * (1 / 16) ^ 2 := by
        apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by norm_num)
      nlinarith
    have h3c : 3 * c * Y ≤ 33 / 10 * c := by nlinarith
    have hcP : c ≤ γ ^ 2 * Pw / 8 := by nlinarith
    have hbr : γ ^ 2 / 8 * Pw + exp 1 / 2 * Pw ^ 2 + 3 * c * Y - γ ^ 2 * Pw ≤ 0 := by
      have : exp 1 / 2 * Pw ^ 2 ≤ 3 / 2 * (γ ^ 2 / 16 * Pw) := by
        apply mul_le_mul (by linarith) hP2 (by positivity) (by norm_num)
      nlinarith
    have : (1 + 3 * c) * Pw * Y - γ ^ 2 * Pw ^ 2 - Pw ^ 2 - Pw =
        Pw * (γ ^ 2 / 8 * Pw + exp 1 / 2 * Pw ^ 2 + 3 * c * Y - γ ^ 2 * Pw) := by
      rw [hY]; ring
    have : Pw * (γ ^ 2 / 8 * Pw + exp 1 / 2 * Pw ^ 2 + 3 * c * Y - γ ^ 2 * Pw) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hP0.le hbr
    linarith
  · -- Case P < θ₀/2.
    have hQ := h.Q_le_of_le hcase.le
    have hPp : Pp ≤ θ / 2 * (1 + 3 * c) := hP'Q.trans hQ
    have hPp0 : 0 ≤ Pp := hP0.le.trans hPP'
    have hθ1 := h.theta_le'
    have hPw1 : Pw ≤ 1 / 16 := by linarith
    have hY2 : Y ≤ 1 + θ := by
      have t1 : γ ^ 2 / 8 * Pw ≤ 1 / 8 * Pw :=
        mul_le_mul_of_nonneg_right (by linarith) hP0.le
      have t2 : Pw ^ 2 ≤ 1 / 16 * Pw := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hPw1 hP0.le
      have t3 : exp 1 / 2 * Pw ^ 2 ≤ 3 / 2 * (1 / 16 * Pw) :=
        mul_le_mul (by linarith) t2 (by positivity) (by norm_num)
      rw [hY]; linarith
    have t4 : Pp * Y ≤ θ / 2 * (1 + 3 * c) * (1 + θ) :=
      mul_le_mul hPp hY2 hY0.le (by positivity)
    have t5 : c * θ ≤ c * (1 / 16) := mul_le_mul_of_nonneg_left hθ1 hc0
    have t6 : (1 + 3 * c) * (1 + θ) < 2 := by nlinarith
    have t7 : θ / 2 * ((1 + 3 * c) * (1 + θ)) < θ / 2 * 2 :=
      mul_lt_mul_of_pos_left t6 (by positivity)
    have t8 : 0 ≤ γ ^ 2 * Pw ^ 2 := by positivity
    have t9 : 0 ≤ Pw ^ 2 := by positivity
    have : θ / 2 * (1 + 3 * c) * (1 + θ) = θ / 2 * ((1 + 3 * c) * (1 + θ)) := by ring
    linarith

/-! #### Lemma 6 (ii): descent -/

theorem descent (hw : P z η w ≤ θ) :
    F z lam (gdStep z η lam w) ≤ F z lam w - η / 2 * ‖gradF z lam w‖ ^ 2 := by
  have hη := h.eta_pos
  have hn' := h.n_pos'
  set ρ := η * lam with hρ
  set Pw := P z η w with hPw
  set g := gradF z lam w with hg
  set d := gdStep z η lam w - w with hd
  have hdg : d = -(η • g) := by rw [hd, gdStep]; abel
  have hwd : gdStep z η lam w = w + d := by rw [hd]; abel
  have hP0 : 0 < Pw := P_pos h.sep.n_pos hη w
  have hvP : ‖v z η w‖ ≤ Pw := norm_v_le h.sep.norm_le hη.le w
  set M := exp Pw with hM
  -- curvature bound along the segment, per sample
  have hcurv : ∀ k, ∀ u ∈ uIcc ⟪z k, w⟫ (⟪z k, w⟫ + ⟪z k, d⟫),
      sig u ≤ M * sig ⟪z k, w⟫ ^ (1 - ρ) := by
    intro k u hu
    have hm := h.margin_pos hw k
    have hδ : ⟪z k, d⟫ = -ρ * ⟪z k, w⟫ + ⟪z k, v z η w⟫ := by
      have := inner_gdStep (z := z) η lam w k
      rw [hwd, inner_add_right] at this
      linarith
    have hεP : |⟪z k, v z η w⟫| ≤ Pw := (abs_inner_z_le h.sep.norm_le k _).trans hvP
    have hulow : (1 - ρ) * ⟪z k, w⟫ - Pw ≤ u := by
      have l1 : (1 - ρ) * ⟪z k, w⟫ - Pw ≤ ⟪z k, w⟫ := by nlinarith [h.rho_nonneg]
      have l2 : (1 - ρ) * ⟪z k, w⟫ - Pw ≤ ⟪z k, w⟫ + ⟪z k, d⟫ := by
        rw [hδ]; linarith [(abs_le.1 hεP).1]
      rcases Set.mem_uIcc.1 hu with hu | hu <;> linarith [hu.1]
    calc sig u ≤ sig ((1 - ρ) * ⟪z k, w⟫ - Pw) := sig_anti hulow
      _ ≤ exp Pw * sig ((1 - ρ) * ⟪z k, w⟫) := sig_sub_le _ hP0.le
      _ ≤ M * sig ⟪z k, w⟫ ^ (1 - ρ) :=
          mul_le_mul_of_nonneg_left (h.sig_shrink_le_pow k) (exp_pos _).le
  -- per-sample Taylor bound
  have hterm : ∀ k, ell ⟪z k, gdStep z η lam w⟫ ≤ ell ⟪z k, w⟫ - sig ⟪z k, w⟫ * ⟪z k, d⟫
      + M / 2 * ‖d‖ ^ 2 * sig ⟪z k, w⟫ ^ (1 - ρ) := by
    intro k
    rw [hwd, inner_add_right]
    have := ell_taylor_le ⟪z k, w⟫ ⟪z k, d⟫ (hcurv k)
    have hsq : ⟪z k, d⟫ ^ 2 ≤ ‖d‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_z_le h.sep.norm_le k d) 2
    have : 0 ≤ M * sig ⟪z k, w⟫ ^ (1 - ρ) / 2 := by
      have := (sig_pos ⟪z k, w⟫).le; positivity
    have := mul_le_mul_of_nonneg_left hsq this
    nlinarith
  -- sum over samples
  set q : E := (1 / n : ℝ) • ∑ i, sig ⟪z i, w⟫ • z i with hq
  have hqd : ⟪q, d⟫ = 1 / n * ∑ i, sig ⟪z i, w⟫ * ⟪z i, d⟫ := by
    rw [hq, real_inner_smul_left, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have hJ := mean_rpow_le h.sep.n_pos (fun i => sig ⟪z i, w⟫) (fun i => (sig_pos _).le)
    (p := 1 - ρ) (by linarith [h.rho_le_one]) (by linarith [h.rho_nonneg])
  have hL : 1 / n * ∑ k, ell ⟪z k, gdStep z η lam w⟫ ≤ 1 / n * ∑ k, ell ⟪z k, w⟫
      - ⟪q, d⟫ + M / 2 * G z w ^ (1 - ρ) * ‖d‖ ^ 2 := by
    have h1 : 1 / n * ∑ k, ell ⟪z k, gdStep z η lam w⟫ ≤ 1 / n * ∑ k, (ell ⟪z k, w⟫
        - sig ⟪z k, w⟫ * ⟪z k, d⟫ + M / 2 * ‖d‖ ^ 2 * sig ⟪z k, w⟫ ^ (1 - ρ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
    have h2 : 1 / n * ∑ k, (ell ⟪z k, w⟫ - sig ⟪z k, w⟫ * ⟪z k, d⟫
        + M / 2 * ‖d‖ ^ 2 * sig ⟪z k, w⟫ ^ (1 - ρ)) = 1 / n * ∑ k, ell ⟪z k, w⟫
        - ⟪q, d⟫ + M / 2 * ‖d‖ ^ 2 * (1 / n * ∑ k, sig ⟪z k, w⟫ ^ (1 - ρ)) := by
      rw [hqd]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have h3 : M / 2 * ‖d‖ ^ 2 * (1 / n * ∑ k, sig ⟪z k, w⟫ ^ (1 - ρ)) ≤
        M / 2 * G z w ^ (1 - ρ) * ‖d‖ ^ 2 := by
      have : M / 2 * ‖d‖ ^ 2 * (1 / n * ∑ k, sig ⟪z k, w⟫ ^ (1 - ρ)) ≤
          M / 2 * ‖d‖ ^ 2 * G z w ^ (1 - ρ) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      linarith
    linarith
  -- the gradient
  have hgd : ⟪g, d⟫ = lam * ⟪w, d⟫ - ⟪q, d⟫ := by
    rw [hg, gradF, inner_sub_left, real_inner_smul_left]
  have hgd2 : ⟪g, d⟫ = -η * ‖g‖ ^ 2 := by
    rw [hdg, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hd2 : ‖d‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [hdg, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
  -- the step-size condition `η(λ + M G^{1-ρ}) ≤ 1`
  have hQ := h.Q_le_of_stable hw
  have hMQ : M * (η * G z w ^ (1 - ρ)) ≤ 2 * θ := by
    have hθ := h.theta_pos
    have hM' : M ≤ exp θ := exp_le_exp.2 hw
    have : M * (η * G z w ^ (1 - ρ)) ≤ exp θ * (θ * exp (2 * c)) :=
      mul_le_mul hM' hQ (by have := G_pos (z := z) h.sep.n_pos w; positivity) (exp_pos _).le
    have h2 : exp θ * (θ * exp (2 * c)) = θ * exp (θ + 2 * c) := by
      rw [exp_add]; ring
    have h3 : exp (θ + 2 * c) ≤ 2 := exp_le_two (by linarith [h.theta_le', h.c_le])
    nlinarith
  have hstep : η * (lam + M * G z w ^ (1 - ρ)) ≤ 1 := by
    have : η * (lam + M * G z w ^ (1 - ρ)) = ρ + M * (η * G z w ^ (1 - ρ)) := by
      rw [hρ]; ring
    rw [this]
    linarith [h.rho_le, h.theta_le']
  -- assemble
  have hF : F z lam (gdStep z η lam w) ≤ F z lam w + ⟪g, d⟫
      + (lam + M * G z w ^ (1 - ρ)) / 2 * ‖d‖ ^ 2 := by
    unfold F
    rw [hwd, norm_add_sq_real w d, hgd]
    rw [hwd] at hL
    nlinarith [h.lam_nonneg]
  rw [hgd2, hd2] at hF
  have hg2 : 0 ≤ ‖g‖ ^ 2 := by positivity
  have : (lam + M * G z w ^ (1 - ρ)) / 2 * (η ^ 2 * ‖g‖ ^ 2) ≤ η / 2 * ‖g‖ ^ 2 := by
    have : (lam + M * G z w ^ (1 - ρ)) / 2 * (η ^ 2 * ‖g‖ ^ 2) =
        (η * (lam + M * G z w ^ (1 - ρ))) * (η / 2 * ‖g‖ ^ 2) := by ring
    rw [this]
    have : 0 ≤ η / 2 * ‖g‖ ^ 2 := by positivity
    nlinarith
  linarith

end StableHyp

end core

end LogReg
