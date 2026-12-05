/-
Lemma 9 of the paper (entry into the stable set in two dimensions): the one-step lemmas
(Steps 2, 3, 4 and 6) and the potential that replaces the integral of Step 5.

We work in an arbitrary real inner product space, with data lying in a plane:
`z k = p_k e₁ + q_k e₂`, where `p_k = ⟪z k, e₁⟫`, `q_k = ⟪z k, e₂⟫` and `‖e₂‖ ≤ 1`.
For `d = 2` such an `e₂` always exists (see `Lemma9.lean`).
A point `w` has coordinates `a = ⟪w, e₁⟫` and `b = ⟪w, e₂⟫`, and `m_k(w) = p_k a + q_k b`.
The two wedges `W₊`, `W₋` are `W_σ = {σ b > γ a / 2}` with `σ = ±1`.
-/
import LogReg.Lemma8

open Real Set Finset Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

set_option linter.unusedSectionVars false

/-! ### The potential of Step 5

With `D = γ²η/(4n)` and `B = γ²θ₀/2`, Step 4 gives the increments `D` (if `m_min ≤ 0`) and
`max{B, D e^{-m}}` (if `m_min > 0`). The function `psi` grows by at least one per step, and
replaces `∫ dm/δ(m)` in the paper. Its value at `m̄ = log(D/B) + log(2n)` is
`(1 + log 2n)/B = 2(1 + ln 2n)/(γ²θ₀)`, the paper's bound. -/

/-- The potential: `x/D - 1` for `x ≤ 0`, `e^x/D` up to `m* = log(D/B)`, then linear with
slope `1/B`. -/
noncomputable def psi (D B x : ℝ) : ℝ :=
  if x ≤ 0 then x / D - 1 else if x ≤ log (D / B) then exp x / D else (1 + x - log (D / B)) / B

section psi

variable {D B : ℝ} (hD : 0 < D) (hB : 0 < B) (hBD : B < D)
include hD hB hBD

lemma mstar_pos : 0 < log (D / B) := log_pos (by rw [one_lt_div hB]; exact hBD)

lemma exp_mstar : exp (log (D / B)) = D / B := exp_log (by positivity)

lemma psi_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi D B x = x / D - 1 := by
  simp [psi, hx]

lemma psi_of_mid {x : ℝ} (hx : 0 < x) (hx' : x ≤ log (D / B)) : psi D B x = exp x / D := by
  simp [psi, not_le.2 hx, hx']

lemma psi_of_large {x : ℝ} (hx : log (D / B) < x) :
    psi D B x = (1 + x - log (D / B)) / B := by
  have h0 : ¬ x ≤ 0 := by linarith [mstar_pos hD hB hBD]
  simp [psi, h0, not_le.2 hx]

lemma psi_pos {x : ℝ} (hx : 0 < x) : 0 < psi D B x := by
  rcases le_or_gt x (log (D / B)) with h | h
  · rw [psi_of_mid hD hB hBD hx h]; positivity
  · rw [psi_of_large hD hB hBD h]
    have : 0 < 1 + x - log (D / B) := by linarith
    positivity

/-- **The potential grows by one per step.** -/
lemma psi_incr {x x' : ℝ} (h0 : x ≤ 0 → x + D ≤ x')
    (h1 : 0 < x → x + B ≤ x' ∧ x + D * exp (-x) ≤ x') :
    psi D B x + 1 ≤ psi D B x' := by
  have hms := mstar_pos hD hB hBD
  set ms := log (D / B) with hmsdef
  rcases le_or_gt x 0 with hx | hx
  · have hx' := h0 hx
    rw [psi_of_nonpos hD hB hBD hx]
    rcases le_or_gt x' 0 with hy | hy
    · rw [psi_of_nonpos hD hB hBD hy]
      have : (x + D) / D ≤ x' / D := div_le_div_of_nonneg_right hx' hD.le
      rw [add_div, div_self hD.ne'] at this
      linarith
    · have := psi_pos hD hB hBD hy
      have : x / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hD.le
      linarith
  · obtain ⟨hB', hD'⟩ := h1 hx
    have hy : 0 < x' := by linarith
    rcases le_or_gt x ms with hxm | hxm
    · rw [psi_of_mid hD hB hBD hx hxm]
      rcases le_or_gt x' ms with hym | hym
      · rw [psi_of_mid hD hB hBD hy hym]
        have e1 : exp x * (1 + (x' - x)) ≤ exp x' := by
          have := add_one_le_exp (x' - x)
          calc exp x * (1 + (x' - x)) ≤ exp x * exp (x' - x) :=
                mul_le_mul_of_nonneg_left (by linarith) (exp_pos x).le
            _ = exp x' := by rw [← exp_add]; ring_nf
        have e2 : exp x * (D * exp (-x)) = D := by
          rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        have e3 : exp x + D ≤ exp x' := by
          have : exp x * (D * exp (-x)) ≤ exp x * (x' - x) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos x).le
          nlinarith
        have : (exp x + D) / D ≤ exp x' / D := div_le_div_of_nonneg_right e3 hD.le
        rw [add_div, div_self hD.ne'] at this
        linarith
      · rw [psi_of_large hD hB hBD hym]
        -- u = ms - x ≥ 0, y = x' - ms > 0, u + y ≥ B e^u
        set u := ms - x with hu
        set y := x' - ms with hy'
        have hu0 : 0 ≤ u := by linarith
        have hy0 : 0 < y := by linarith
        have hexpx : exp x = D / B * exp (-u) := by
          rw [← exp_mstar hD hB hBD, ← exp_add]; congr 1; rw [hu]; ring
        have huy : B * exp u ≤ u + y := by
          have : D * exp (-x) = B * exp u := by
            have : exp (-x) = B / D * exp u := by
              rw [show -x = -ms + u by rw [hu]; ring, exp_add, exp_neg, exp_mstar hD hB hBD]
              field_simp
            rw [this]; field_simp
          have : x' - x = u + y := by rw [hu, hy']; ring
          linarith
        have hem : 0 < exp (-u) := exp_pos _
        have hem1 : exp (-u) ≤ 1 := exp_le_one_iff.2 (by linarith)
        have k1 : u * exp (-u) ≤ 1 - exp (-u) := by
          have := add_one_le_exp u
          have h2 : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
          nlinarith
        have k2 : y * exp (-u) ≤ y := mul_le_of_le_one_right hy0.le hem1
        have k3 : B ≤ (u + y) * exp (-u) := by
          have h2 : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
          have := mul_le_mul_of_nonneg_right huy hem.le
          nlinarith
        have key : B ≤ 1 + y - exp (-u) := by nlinarith
        rw [hexpx]
        have e : D / B * exp (-u) / D = exp (-u) / B := by field_simp
        rw [e, show 1 + x' - ms = 1 + y by rw [hy']; ring]
        rw [div_add_one hB.ne', div_le_div_iff_of_pos_right hB]
        linarith
    · have hym : ms < x' := by linarith
      rw [psi_of_large hD hB hBD hxm, psi_of_large hD hB hBD hym, div_add_one hB.ne',
        div_le_div_iff_of_pos_right hB]
      linarith

/-- Upper bound: below `m̄ = m* + log(2n)`, `psi ≤ (1 + log 2n)/B`. -/
lemma psi_le {L x : ℝ} (hL : 0 ≤ L) (hx : x ≤ log (D / B) + L) : psi D B x ≤ (1 + L) / B := by
  have hms := mstar_pos hD hB hBD
  rcases le_or_gt x 0 with h | h
  · rw [psi_of_nonpos hD hB hBD h]
    have : x / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hD.le
    have : 0 ≤ (1 + L) / B := by positivity
    linarith
  rcases le_or_gt x (log (D / B)) with h' | h'
  · rw [psi_of_mid hD hB hBD h h']
    calc exp x / D ≤ exp (log (D / B)) / D :=
          div_le_div_of_nonneg_right (exp_le_exp.2 h') hD.le
      _ = 1 / B := by rw [exp_mstar hD hB hBD]; field_simp
      _ ≤ (1 + L) / B := div_le_div_of_nonneg_right (by linarith) hB.le
  · rw [psi_of_large hD hB hBD h']
    exact div_le_div_of_nonneg_right (by linarith) hB.le

/-- Lower bound: for `x ≥ -M` with `M ≥ 0`, `psi x ≥ -M/D - 1`. -/
lemma psi_ge {M x : ℝ} (hM : 0 ≤ M) (hx : -M ≤ x) : -M / D - 1 ≤ psi D B x := by
  rcases le_or_gt x 0 with h | h
  · rw [psi_of_nonpos hD hB hBD h]
    have : -M / D ≤ x / D := div_le_div_of_nonneg_right hx hD.le
    linarith
  · have := psi_pos hD hB hBD h
    have : -M / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
    linarith

end psi

/-! ### Setting and one-step lemmas -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {z : Fin n → E}

/-- `K_* = 4n/γ² + 32(1 + ln 2n)/γ⁴ + 3`, equation (3). -/
noncomputable def Kstar (γ : ℝ) (n : ℕ) : ℝ := 4 * n / γ ^ 2 + 32 * (1 + log (2 * n)) / γ ^ 4 + 3

/-- Membership in the wedge `W_σ = {σ b > γ a / 2}`. -/
def inW (γ : ℝ) (e₁ e₂ : E) (σ : ℝ) (w : E) : Prop := γ * ⟪w, e₁⟫ / 2 < σ * ⟪w, e₂⟫

/-- Hypotheses of Lemma 9 in abstract form. `Kd` is (d) of Step 0 (from (K1), (K2)),
`Kc` is (c) of Step 0 (from `λ ≤ λ₀` and (K2)), and `K3` is (K3). -/
structure WedgeHyp (z : Fin n → E) (γ : ℝ) (e₁ e₂ : E) (η lam θ : ℝ) : Prop where
  sep : Separable z γ e₁
  e₂_norm : ‖e₂‖ ≤ 1
  plane : ∀ k, z k = ⟪z k, e₁⟫ • e₁ + ⟪z k, e₂⟫ • e₂
  n_le_eta : (n : ℝ) ≤ η
  lam_pos : 0 < lam
  theta_eq : θ = γ ^ 2 / 16
  Kd : η * lam * log (η / θ) ≤ γ ^ 2 * θ / 8
  Kc : 2 * η * exp (-(γ * (γ * θ / (2 * (η * lam))))) ≤ γ ^ 2 * θ / 4
  K3 : η * lam * Kstar γ n ≤ γ ^ 2 / 4

/-- The smallest margin `m_min(w)`. -/
noncomputable def mmin (z : Fin n → E) (w : E) : ℝ := ⨅ k, ⟪z k, w⟫

lemma mmin_le (w : E) (k : Fin n) : mmin z w ≤ ⟪z k, w⟫ :=
  ciInf_le (Set.finite_range _).bddBelow k

namespace WedgeHyp

variable {γ : ℝ} {e₁ e₂ : E} {η lam θ : ℝ} (h : WedgeHyp z γ e₁ e₂ η lam θ)
include h

lemma n_pos' : (0 : ℝ) < n := by exact_mod_cast h.sep.n_pos
lemma one_le_n : (1 : ℝ) ≤ n := by exact_mod_cast h.sep.n_pos
lemma eta_pos : 0 < η := lt_of_lt_of_le h.n_pos' h.n_le_eta
lemma one_le_eta : 1 ≤ η := le_trans h.one_le_n h.n_le_eta
lemma gamma_pos : 0 < γ := h.sep.gamma_pos
lemma gamma_le_one : γ ≤ 1 := h.sep.gamma_le_one
lemma gamma_sq_le_one : γ ^ 2 ≤ 1 := by nlinarith [h.gamma_pos, h.gamma_le_one]
lemma rho_pos : 0 < η * lam := mul_pos h.eta_pos h.lam_pos
lemma theta_pos : 0 < θ := by rw [h.theta_eq]; have := h.gamma_pos; positivity
lemma theta_le : θ ≤ 1 / 16 := by rw [h.theta_eq]; linarith [h.gamma_sq_le_one]

lemma Kstar_ge : 3 ≤ Kstar γ n := by
  unfold Kstar
  have hγ := h.gamma_pos
  have : 0 ≤ log (2 * n) := log_nonneg (by linarith [h.one_le_n])
  have : 0 ≤ 4 * (n : ℝ) / γ ^ 2 := by have := h.n_pos'; positivity
  have : 0 ≤ 32 * (1 + log (2 * n)) / γ ^ 4 := by positivity
  linarith

lemma rho_le : η * lam ≤ 1 / 12 := by
  have := h.K3; have := h.Kstar_ge; have := h.gamma_sq_le_one; have := h.rho_pos
  nlinarith

lemma theta_le_eta_div : θ ≤ η / n := by
  have : 1 ≤ η / n := by rw [le_div_iff₀ h.n_pos']; linarith [h.n_le_eta]
  linarith [h.theta_le]

/-- `A = γ θ₀ / (2ρ)`. -/
noncomputable def A (_h : WedgeHyp z γ e₁ e₂ η lam θ) : ℝ := γ * θ / (2 * (η * lam))

lemma A_pos : 0 < h.A := by
  unfold A; have := h.gamma_pos; have := h.theta_pos; have := h.rho_pos; positivity

lemma mbar_nonneg : 0 ≤ log (η / θ) :=
  log_nonneg (by rw [le_div_iff₀ h.theta_pos]; linarith [h.theta_le, h.one_le_eta])

/-- Step 0 (a): `γ A ≥ 2 m̄`. -/
lemma two_mbar_le : 2 * log (η / θ) ≤ γ * h.A := by
  unfold A
  have hρ := h.rho_pos
  have := h.Kd
  have hm := h.mbar_nonneg
  rw [show γ * (γ * θ / (2 * (η * lam))) = γ ^ 2 * θ / (2 * (η * lam)) by ring,
    le_div_iff₀ (by positivity)]
  nlinarith

/-! #### Coordinates -/

lemma margin_eq (k : Fin n) (w : E) :
    ⟪z k, w⟫ = ⟪z k, e₁⟫ * ⟪w, e₁⟫ + ⟪z k, e₂⟫ * ⟪w, e₂⟫ := by
  conv_lhs => rw [h.plane k]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm w e₁,
    real_inner_comm w e₂]

lemma p_ge (k : Fin n) : γ ≤ ⟪z k, e₁⟫ := h.sep.sep k

lemma abs_q_le (k : Fin n) : |⟪z k, e₂⟫| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans
    (by have := h.sep.norm_le k; have := h.e₂_norm; nlinarith [norm_nonneg (z k), norm_nonneg e₂])

lemma inner_step (w e : E) :
    ⟪gdStep z η lam w, e⟫ = (1 - η * lam) * ⟪w, e⟫ + ⟪v z η w, e⟫ := by
  rw [gdStep_eq, inner_add_left, real_inner_smul_left]

lemma va_ge (w : E) : γ * P z η w ≤ ⟪v z η w, e₁⟫ :=
  inner_v_e₁ h.sep.sep h.eta_pos.le w

/-- Step 1, one step: `a⁺ ≥ (1-ρ) a + γ P`. -/
lemma a_step (w : E) : (1 - η * lam) * ⟪w, e₁⟫ + γ * P z η w ≤ ⟪gdStep z η lam w, e₁⟫ := by
  rw [h.inner_step]; linarith [h.va_ge w]

lemma a_step' (w : E) : (1 - η * lam) * ⟪w, e₁⟫ ≤ ⟪gdStep z η lam w, e₁⟫ := by
  have := h.a_step w
  have : 0 ≤ γ * P z η w := mul_nonneg h.gamma_pos.le (P_pos h.sep.n_pos h.eta_pos w).le
  linarith

/-- `|v_b| ≤ P` and `γ |v_b| ≤ v_a`. -/
lemma vb_bounds (w : E) :
    |⟪v z η w, e₂⟫| ≤ P z η w ∧ γ * |⟪v z η w, e₂⟫| ≤ ⟪v z η w, e₁⟫ := by
  have h1 : |⟪v z η w, e₂⟫| ≤ P z η w := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := norm_v_le h.sep.norm_le h.eta_pos.le w
    have := h.e₂_norm
    have := norm_nonneg (v z η w)
    nlinarith
  exact ⟨h1, (mul_le_mul_of_nonneg_left h1 h.gamma_pos.le).trans (h.va_ge w)⟩

/-! #### Step 2: the two wedges -/

/-- If `P(w) > θ₀`, some margin is below `m̄ = ln(η/θ₀)`. -/
lemma exists_small (w : E) (hout : θ < P z η w) : ∃ k, ⟪z k, w⟫ < log (η / θ) := by
  by_contra hcon
  push Not at hcon
  have hη := h.eta_pos
  have hθ := h.theta_pos
  have hs : ∀ k, sig ⟪z k, w⟫ ≤ θ / η := by
    intro k
    refine (sig_le_exp_neg _).trans ?_
    calc exp (-⟪z k, w⟫) ≤ exp (-log (η / θ)) := exp_le_exp.2 (by linarith [hcon k])
      _ = θ / η := by rw [exp_neg, exp_log (by positivity), inv_div]
  have : P z η w ≤ θ := by
    rw [P_eq_sum]
    have : ∑ k, sig ⟪z k, w⟫ ≤ ∑ _k : Fin n, θ / η := Finset.sum_le_sum fun k _ => hs k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have hn := h.n_pos'
    calc η / n * ∑ k, sig ⟪z k, w⟫ ≤ η / n * (n * (θ / η)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = θ := by field_simp
  linarith

omit h in
lemma sigma_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- **Step 2.** If `a ≥ A` and `P(w) > θ₀`, then `w` lies in `W₊` or in `W₋`. -/
lemma wedge (w : E) (ha : h.A ≤ ⟪w, e₁⟫) (hout : θ < P z η w) :
    inW γ e₁ e₂ 1 w ∨ inW γ e₁ e₂ (-1) w := by
  obtain ⟨k, hk⟩ := h.exists_small w hout
  have hA := h.A_pos
  have hm := h.two_mbar_le
  have hγ := h.gamma_pos
  have hp : γ * ⟪w, e₁⟫ ≤ ⟪z k, e₁⟫ * ⟪w, e₁⟫ :=
    mul_le_mul_of_nonneg_right (h.p_ge k) (by linarith)
  have hqb : ⟪z k, e₂⟫ * ⟪w, e₂⟫ < -(γ * ⟪w, e₁⟫ / 2) := by
    rw [h.margin_eq k w] at hk
    have : γ * h.A ≤ γ * ⟪w, e₁⟫ := mul_le_mul_of_nonneg_left ha hγ.le
    linarith
  have habs : γ * ⟪w, e₁⟫ / 2 < |⟪w, e₂⟫| := by
    have h1 : |⟪z k, e₂⟫ * ⟪w, e₂⟫| ≤ |⟪w, e₂⟫| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (h.abs_q_le k)
    have h2 : γ * ⟪w, e₁⟫ / 2 < |⟪z k, e₂⟫ * ⟪w, e₂⟫| := by
      rw [abs_of_neg (by have : 0 < γ * ⟪w, e₁⟫ := by nlinarith
                         linarith)]
      linarith
    linarith
  unfold inW
  rcases le_or_gt 0 ⟪w, e₂⟫ with hb | hb
  · left; rw [abs_of_nonneg hb] at habs; linarith
  · right; rw [abs_of_neg hb] at habs; linarith

/-! #### Step 3: in `W_σ`, only the samples with `σ q_k < 0` are active -/

lemma big_margin {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : E) (ha : h.A ≤ ⟪w, e₁⟫)
    (hW : inW γ e₁ e₂ σ w) (k : Fin n) (hk : 0 ≤ σ * ⟪z k, e₂⟫) :
    γ * h.A ≤ ⟪z k, w⟫ := by
  have hA := h.A_pos
  have hγ := h.gamma_pos
  unfold inW at hW
  rw [h.margin_eq k w]
  have e : ⟪z k, e₂⟫ * ⟪w, e₂⟫ = (σ * ⟪z k, e₂⟫) * (σ * ⟪w, e₂⟫) := by
    have := sigma_sq hσ
    calc ⟪z k, e₂⟫ * ⟪w, e₂⟫ = (σ * σ) * (⟪z k, e₂⟫ * ⟪w, e₂⟫) := by rw [this, one_mul]
      _ = _ := by ring
  have hb : 0 ≤ σ * ⟪w, e₂⟫ := by
    have : 0 ≤ γ * ⟪w, e₁⟫ / 2 := by have := h.A_pos; nlinarith
    linarith
  have h1 : 0 ≤ ⟪z k, e₂⟫ * ⟪w, e₂⟫ := by rw [e]; exact mul_nonneg hk hb
  have h2 : γ * h.A ≤ ⟪z k, e₁⟫ * ⟪w, e₁⟫ := by
    have := h.p_ge k
    calc γ * h.A ≤ γ * ⟪w, e₁⟫ := mul_le_mul_of_nonneg_left ha hγ.le
      _ ≤ ⟪z k, e₁⟫ * ⟪w, e₁⟫ := mul_le_mul_of_nonneg_right this (by linarith)
  linarith

/-- **Step 3.** In `W_σ` (with `a ≥ A` and `P > θ₀`) the smallest margin is attained at a
sample with `σ q_k < 0`, and it is below `m̄`. -/
lemma argmin {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : E) (ha : h.A ≤ ⟪w, e₁⟫)
    (hout : θ < P z η w) (hW : inW γ e₁ e₂ σ w) :
    ∃ k, σ * ⟪z k, e₂⟫ < 0 ∧ mmin z w = ⟪z k, w⟫ ∧ ⟪z k, w⟫ < log (η / θ) := by
  have : Nonempty (Fin n) := ⟨⟨0, h.sep.n_pos⟩⟩
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k => ⟪z k, w⟫)
  obtain ⟨l, hl⟩ := h.exists_small w hout
  have hkm : ⟪z k, w⟫ < log (η / θ) := by
    have : ⟪z k, w⟫ ≤ ⟪z l, w⟫ := by rw [hk]; exact ciInf_le (Set.finite_range _).bddBelow l
    linarith
  refine ⟨k, ?_, hk.symm, hkm⟩
  by_contra hq
  push Not at hq
  have := h.big_margin hσ w ha hW k hq
  linarith [h.two_mbar_le, h.mbar_nonneg]

lemma P_ge_sig (w : E) (k : Fin n) : η / n * sig ⟪z k, w⟫ ≤ P z η w := by
  rw [P_eq_sum]
  apply mul_le_mul_of_nonneg_left _ (by have := h.n_pos'; have := h.eta_pos; positivity)
  exact Finset.single_le_sum (f := fun i => sig ⟪z i, w⟫) (fun i _ => (sig_pos _).le)
    (Finset.mem_univ k)

lemma P_ge_sig_mmin (w : E) : η / n * sig (mmin z w) ≤ P z η w := by
  have : Nonempty (Fin n) := ⟨⟨0, h.sep.n_pos⟩⟩
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k => ⟪z k, w⟫)
  have : mmin z w = ⟪z k, w⟫ := hk.symm
  rw [this]; exact h.P_ge_sig w k

/-! #### Step 4: progress inside a wedge -/

/-- **Step 4.** If `w, w⁺ ∈ W_σ` (with `a, a⁺ ≥ A` and `P, P⁺ > θ₀`), then
`m_min(w⁺) ≥ (1-ρ) m_min(w) + γ² P(w) - 2η e^{-γA}`. -/
lemma step4 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : E) (ha : h.A ≤ ⟪w, e₁⟫)
    (ha' : h.A ≤ ⟪gdStep z η lam w, e₁⟫) (hout' : θ < P z η (gdStep z η lam w))
    (hW : inW γ e₁ e₂ σ w) (hW' : inW γ e₁ e₂ σ (gdStep z η lam w)) :
    (1 - η * lam) * mmin z w + γ ^ 2 * P z η w - 2 * η * exp (-(γ * h.A)) ≤
      mmin z (gdStep z η lam w) := by
  obtain ⟨k, hkq, hkm, -⟩ := h.argmin hσ _ ha' hout' hW'
  rw [hkm, inner_gdStep]
  have hρ1 : 0 ≤ 1 - η * lam := by linarith [h.rho_le]
  have h1 : (1 - η * lam) * mmin z w ≤ (1 - η * lam) * ⟪z k, w⟫ :=
    mul_le_mul_of_nonneg_left (mmin_le w k) hρ1
  -- termwise bound
  have hγ := h.gamma_pos
  have hγ2 := h.gamma_sq_le_one
  set eA := exp (-(γ * h.A)) with heA
  have hterm : ∀ l, γ ^ 2 * sig ⟪z l, w⟫ - 2 * eA ≤ sig ⟪z l, w⟫ * ⟪z l, z k⟫ := by
    intro l
    have hs := sig_pos ⟪z l, w⟫
    have heA0 : 0 < eA := exp_pos _
    by_cases hl : σ * ⟪z l, e₂⟫ < 0
    · have hzz : γ ^ 2 ≤ ⟪z l, z k⟫ := by
        rw [h.margin_eq l (z k)]
        have hpp : γ ^ 2 ≤ ⟪z l, e₁⟫ * ⟪z k, e₁⟫ := by
          have := h.p_ge l; have := h.p_ge k; nlinarith
        have hqq : 0 ≤ ⟪z l, e₂⟫ * ⟪z k, e₂⟫ := by
          have e : ⟪z l, e₂⟫ * ⟪z k, e₂⟫ = (σ * ⟪z l, e₂⟫) * (σ * ⟪z k, e₂⟫) := by
            have := sigma_sq hσ
            calc ⟪z l, e₂⟫ * ⟪z k, e₂⟫ = (σ * σ) * (⟪z l, e₂⟫ * ⟪z k, e₂⟫) := by
                  rw [this, one_mul]
              _ = _ := by ring
          rw [e]; nlinarith
        linarith
      have := mul_le_mul_of_nonneg_left hzz hs.le
      nlinarith
    · push Not at hl
      have hbig := h.big_margin hσ w ha hW l hl
      have hsl : sig ⟪z l, w⟫ ≤ eA :=
        (sig_le_exp_neg _).trans (exp_le_exp.2 (by linarith))
      have hzz : -1 ≤ ⟪z l, z k⟫ := by
        have := abs_real_inner_le_norm (z l) (z k)
        have := h.sep.norm_le l; have := h.sep.norm_le k; have : ‖z l‖ * ‖z k‖ ≤ 1 := by nlinarith [norm_nonneg (z l), norm_nonneg (z k)]
        linarith [neg_abs_le ⟪z l, z k⟫]
      have : -sig ⟪z l, w⟫ ≤ sig ⟪z l, w⟫ * ⟪z l, z k⟫ := by nlinarith
      nlinarith
  have hv : ⟪z k, v z η w⟫ = η / n * ∑ l, sig ⟪z l, w⟫ * ⟪z l, z k⟫ := by
    rw [real_inner_comm, inner_v]
  have hsum : γ ^ 2 * P z η w - 2 * η * eA ≤ ⟪z k, v z η w⟫ := by
    rw [hv]
    have hn := h.n_pos'
    have hη := h.eta_pos
    have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      hterm l) (by positivity : (0 : ℝ) ≤ η / n)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    rw [P_eq_sum]
    have e : η / n * (γ ^ 2 * ∑ l, sig ⟪z l, w⟫ - n * (2 * eA)) =
        γ ^ 2 * (η / n * ∑ l, sig ⟪z l, w⟫) - 2 * η * eA := by field_simp
    linarith
  linarith

omit h in
/-- `s(m) ≥ 1/2` for `m ≤ 0`. -/
lemma sig_ge_half {m : ℝ} (hm : m ≤ 0) : 1 / 2 ≤ sig m := by
  have := sig_anti hm; rwa [sig_zero] at this

omit h in
/-- `s(m) ≥ e^{-m}/2` for `m ≥ 0`. -/
lemma sig_ge_exp {m : ℝ} (hm : 0 ≤ m) : exp (-m) / 2 ≤ sig m := by
  unfold sig
  have h1 : 1 ≤ exp m := one_le_exp hm
  rw [exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  rw [show (1 + exp m)⁻¹ * 2 = 2 / (1 + exp m) by ring,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (exp_pos m)]
  linarith

/-- The constants `D = γ²η/(4n)` and `B = γ²θ₀/2` of the potential. -/
noncomputable def D (_h : WedgeHyp z γ e₁ e₂ η lam θ) : ℝ := γ ^ 2 * η / (4 * n)
noncomputable def B (_h : WedgeHyp z γ e₁ e₂ η lam θ) : ℝ := γ ^ 2 * θ / 2

lemma D_pos : 0 < h.D := by
  unfold D; have := h.gamma_pos; have := h.eta_pos; have := h.n_pos'; positivity
lemma B_pos : 0 < h.B := by
  unfold B; have := h.gamma_pos; have := h.theta_pos; positivity
lemma B_lt_D : h.B < h.D := by
  unfold B D
  have hγ := h.gamma_pos
  have hn := h.n_pos'
  have : θ / 2 < η / (4 * n) := by
    have : 1 / 4 ≤ η / (4 * n) := by
      rw [le_div_iff₀ (by positivity)]; linarith [h.n_le_eta]
    linarith [h.theta_le]
  have : γ ^ 2 * (θ / 2) < γ ^ 2 * (η / (4 * n)) := mul_lt_mul_of_pos_left this (by positivity)
  calc γ ^ 2 * θ / 2 = γ ^ 2 * (θ / 2) := by ring
    _ < γ ^ 2 * (η / (4 * n)) := this
    _ = γ ^ 2 * η / (4 * n) := by ring

/-- `m* + ln(2n) = m̄`. -/
lemma mstar_add : log (h.D / h.B) + log (2 * n) = log (η / θ) := by
  have := h.D_pos; have := h.B_pos; have hn := h.n_pos'
  rw [← log_mul (by positivity) (by positivity)]
  congr 1
  unfold D B
  have := h.gamma_pos; have := h.theta_pos
  field_simp
  ring

/-- **Step 4, consequence.** Inside a wedge the potential grows by at least one per step. -/
lemma psi_step {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : E) (ha : h.A ≤ ⟪w, e₁⟫)
    (ha' : h.A ≤ ⟪gdStep z η lam w, e₁⟫) (hout : θ < P z η w)
    (hout' : θ < P z η (gdStep z η lam w))
    (hW : inW γ e₁ e₂ σ w) (hW' : inW γ e₁ e₂ σ (gdStep z η lam w)) :
    psi h.D h.B (mmin z w) + 1 ≤ psi h.D h.B (mmin z (gdStep z η lam w)) := by
  have hs4 := h.step4 hσ w ha ha' hout' hW hW'
  have hKc := h.Kc
  have hθη := h.theta_le_eta_div
  have hγ := h.gamma_pos
  have hη := h.eta_pos
  have hn := h.n_pos'
  have hρ := h.rho_pos
  have hPs := h.P_ge_sig_mmin w
  have hEps : 2 * η * exp (-(γ * h.A)) ≤ γ ^ 2 * θ / 4 := by unfold A; exact hKc
  set x := mmin z w with hx
  refine psi_incr h.D_pos h.B_pos h.B_lt_D ?_ ?_
  · intro hx0
    have h1 : x ≤ (1 - η * lam) * x := by nlinarith
    have h2 : η / n * (1 / 2) ≤ P z η w :=
      le_trans (mul_le_mul_of_nonneg_left (sig_ge_half hx0) (by positivity)) hPs
    have h3 : γ ^ 2 * θ / 4 ≤ γ ^ 2 * (η / n) / 4 := by
      have := mul_le_mul_of_nonneg_left hθη (by positivity : (0 : ℝ) ≤ γ ^ 2); linarith
    have h4 : γ ^ 2 * (η / n * (1 / 2)) ≤ γ ^ 2 * P z η w :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have : h.D = γ ^ 2 * (η / n) / 4 := by unfold D; field_simp
    rw [this]
    nlinarith
  · intro hx0
    obtain ⟨k, -, hk, hkm⟩ := h.argmin (σ := σ) hσ w ha hout hW
    have hxm : x < log (η / θ) := by rw [hx, hk]; exact hkm
    have h1 : x - γ ^ 2 * θ / 8 ≤ (1 - η * lam) * x := by
      have := h.Kd
      have : η * lam * x ≤ η * lam * log (η / θ) := mul_le_mul_of_nonneg_left hxm.le hρ.le
      nlinarith
    have hP := hout
    have hhalf : x + γ ^ 2 * P z η w / 2 ≤ mmin z (gdStep z η lam w) := by
      have : γ ^ 2 * θ ≤ γ ^ 2 * P z η w := mul_le_mul_of_nonneg_left hP.le (by positivity)
      nlinarith
    constructor
    · have : h.B ≤ γ ^ 2 * P z η w / 2 := by
        unfold B
        have := mul_le_mul_of_nonneg_left hP.le (by positivity : (0 : ℝ) ≤ γ ^ 2)
        linarith
      linarith
    · have h2 : η / n * (exp (-x) / 2) ≤ P z η w :=
        le_trans (mul_le_mul_of_nonneg_left (sig_ge_exp hx0.le) (by positivity)) hPs
      have : h.D * exp (-x) ≤ γ ^ 2 * P z η w / 2 := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ γ ^ 2 / 2)
        have e : h.D * exp (-x) = γ ^ 2 / 2 * (η / n * (exp (-x) / 2)) := by
          unfold D; field_simp; ring
        rw [e]; linarith
      linarith

/-- The potential is bounded while `P > θ₀`: `psi(m_min) ≤ 32(1 + ln 2n)/γ⁴`. -/
lemma psi_upper (w : E) (hout : θ < P z η w) :
    psi h.D h.B (mmin z w) ≤ 32 * (1 + log (2 * n)) / γ ^ 4 := by
  obtain ⟨k, hk⟩ := h.exists_small w hout
  have hm : mmin z w ≤ log (h.D / h.B) + log (2 * n) := by
    rw [h.mstar_add]; exact (mmin_le w k).trans hk.le
  have := psi_le h.D_pos h.B_pos h.B_lt_D
    (log_nonneg (by linarith [h.one_le_n] : (1 : ℝ) ≤ 2 * n)) hm
  refine this.trans (le_of_eq ?_)
  unfold B
  rw [h.theta_eq]
  have := h.gamma_pos
  field_simp
  ring

/-! #### Step 5: at the start of a stay, `m_min ≥ -η` -/

lemma jump_start {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : E) (ha : h.A ≤ ⟪w, e₁⟫)
    (ha' : h.A ≤ ⟪gdStep z η lam w, e₁⟫) (hout' : θ < P z η (gdStep z η lam w))
    (hW : inW γ e₁ e₂ (-σ) w) (hW' : inW γ e₁ e₂ σ (gdStep z η lam w)) :
    -η ≤ mmin z (gdStep z η lam w) := by
  obtain ⟨k, hkq, hkm, -⟩ := h.argmin hσ _ ha' hout' hW'
  rw [hkm, inner_gdStep]
  have hγ := h.gamma_pos
  have hA := h.A_pos
  have hm0 : 0 ≤ ⟪z k, w⟫ := by
    rw [h.margin_eq k w]
    unfold inW at hW
    have hb : σ * ⟪w, e₂⟫ < 0 := by
      have : 0 ≤ γ * ⟪w, e₁⟫ / 2 := by nlinarith
      linarith
    have e : ⟪z k, e₂⟫ * ⟪w, e₂⟫ = (σ * ⟪z k, e₂⟫) * (σ * ⟪w, e₂⟫) := by
      have := sigma_sq hσ
      calc ⟪z k, e₂⟫ * ⟪w, e₂⟫ = (σ * σ) * (⟪z k, e₂⟫ * ⟪w, e₂⟫) := by rw [this, one_mul]
        _ = _ := by ring
    have : 0 ≤ ⟪z k, e₂⟫ * ⟪w, e₂⟫ := by rw [e]; nlinarith
    have : 0 ≤ ⟪z k, e₁⟫ * ⟪w, e₁⟫ := mul_nonneg (by linarith [h.p_ge k]) (by linarith)
    linarith
  have hv : -P z η w ≤ ⟪z k, v z η w⟫ := by
    have := abs_inner_z_le h.sep.norm_le k (v z η w)
    have := norm_v_le h.sep.norm_le h.eta_pos.le w
    linarith [neg_abs_le ⟪z k, v z η w⟫]
  have hP := P_lt (z := z) h.sep.n_pos h.eta_pos w
  have : 0 ≤ (1 - η * lam) * ⟪z k, w⟫ := mul_nonneg (by linarith [h.rho_le]) hm0
  linarith

/-! #### Step 6: jumps multiply `a` -/

/-- **Step 6.** A jump from `W_σ` to `W_{-σ}` gives `a⁺ ≥ (1-ρ)(1+γ²) a` and `a⁺ ≤ 2η/γ`. -/
lemma jump {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : E) (ha : 0 ≤ ⟪w, e₁⟫)
    (hW : inW γ e₁ e₂ σ w) (hW' : inW γ e₁ e₂ (-σ) (gdStep z η lam w)) :
    (1 - η * lam) * (1 + γ ^ 2) * ⟪w, e₁⟫ ≤ ⟪gdStep z η lam w, e₁⟫ ∧
      ⟪gdStep z η lam w, e₁⟫ ≤ 2 * η / γ := by
  have hγ := h.gamma_pos
  have hγ2 := h.gamma_sq_le_one
  have hρ := h.rho_le
  obtain ⟨hvb1, hvb2⟩ := h.vb_bounds w
  unfold inW at hW hW'
  rw [h.inner_step w e₁, h.inner_step w e₂] at hW'
  rw [h.inner_step]
  set a := ⟪w, e₁⟫
  set b := ⟪w, e₂⟫
  set Va := ⟪v z η w, e₁⟫
  set Vb := ⟪v z η w, e₂⟫
  set ρ := η * lam
  set a' := (1 - ρ) * a + Va with ha'
  have hσVb : -(σ * Vb) ≤ |Vb| := by
    rcases hσ with rfl | rfl
    · simp; exact neg_le_abs Vb
    · simp; exact le_abs_self Vb
  have hρ0 : 0 ≤ 1 - ρ := by linarith
  have hWm : (1 - ρ) * (γ * a / 2) ≤ (1 - ρ) * (σ * b) := mul_le_mul_of_nonneg_left hW.le hρ0
  have e : -σ * ((1 - ρ) * b + Vb) = -((1 - ρ) * (σ * b)) - σ * Vb := by ring
  rw [e] at hW'
  have key : γ * a' / 2 + (1 - ρ) * (γ * a / 2) < -(σ * Vb) := by rw [ha']; linarith
  have hVa : γ * (γ * a' / 2 + (1 - ρ) * (γ * a / 2)) ≤ Va := by
    have := mul_le_mul_of_nonneg_left (key.le.trans hσVb) hγ.le
    linarith
  have hρa : 0 ≤ (1 - ρ) * a := mul_nonneg (by linarith) ha
  constructor
  · have h1 : (1 - ρ) * a * (1 + γ ^ 2 / 2) ≤ a' * (1 - γ ^ 2 / 2) := by nlinarith
    have h2 : (1 - ρ) * (1 + γ ^ 2) * a * (1 - γ ^ 2 / 2) ≤ (1 - ρ) * a * (1 + γ ^ 2 / 2) := by
      have : (1 + γ ^ 2) * (1 - γ ^ 2 / 2) ≤ 1 + γ ^ 2 / 2 := by nlinarith
      nlinarith
    have hpos : 0 < 1 - γ ^ 2 / 2 := by linarith
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hpos
    linarith
  · have hP := P_lt (z := z) h.sep.n_pos h.eta_pos w
    have : γ * a' / 2 < η := by
      have : 0 ≤ (1 - ρ) * (γ * a / 2) := by nlinarith
      linarith
    rw [le_div_iff₀ hγ]
    linarith

end WedgeHyp

end LogReg
