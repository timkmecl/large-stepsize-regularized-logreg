/-
Setting of the paper (Section 2): data, the objective `F`, its gradient, the GD step,
the average logistic weight `G`, `P = η G`, `v = -η ∇L`, and (F1).

We work in an arbitrary real inner product space `E` (the results are dimension-free).
The data are given directly as `z i = y_i x_i`.
-/
import LogReg.Scalar

open Real Set Finset
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

/-- Assumption 1 (separable data), with the data given as `z i = y_i x_i`:
`‖z i‖ ≤ 1`, and a unit vector `e₁` with `⟪z i, e₁⟫ ≥ γ > 0` for all `i`.
(The paper also takes `γ` maximal; Lemmas 6 and 8 do not need this.) -/
structure Separable (z : Fin n → E) (γ : ℝ) (e₁ : E) : Prop where
  n_pos : 0 < n
  norm_le : ∀ i, ‖z i‖ ≤ 1
  gamma_pos : 0 < γ
  e₁_norm : ‖e₁‖ = 1
  sep : ∀ i, γ ≤ ⟪z i, e₁⟫

variable (z : Fin n → E)

/-- The regularized logistic objective `F(w) = (1/n) Σ ℓ(⟪z i, w⟫) + (λ/2)‖w‖²`. -/
noncomputable def F (lam : ℝ) (w : E) : ℝ :=
  (1 / n : ℝ) * ∑ i, ell ⟪z i, w⟫ + lam / 2 * ‖w‖ ^ 2

/-- The gradient of `F`, written out: `∇F(w) = λ w - (1/n) Σ s(⟪z i, w⟫) z i`.
(`hasGradientAt_F` below shows that this is the gradient.) -/
noncomputable def gradF (lam : ℝ) (w : E) : E :=
  lam • w - (1 / n : ℝ) • ∑ i, sig ⟪z i, w⟫ • z i

/-- One GD step `w⁺ = w - η ∇F(w)`. -/
noncomputable def gdStep (η lam : ℝ) (w : E) : E := w - η • gradF z lam w

/-- Average logistic weight `G(w) = (1/n) Σ s(⟪z i, w⟫)`. -/
noncomputable def G (w : E) : ℝ := (1 / n : ℝ) * ∑ i, sig ⟪z i, w⟫

/-- `P(w) = η G(w)`. -/
noncomputable def P (η : ℝ) (w : E) : ℝ := η * G z w

/-- `v(w) = -η ∇L(w) = (η/n) Σ s(⟪z i, w⟫) z i`. -/
noncomputable def v (η : ℝ) (w : E) : E := (η / n : ℝ) • ∑ i, sig ⟪z i, w⟫ • z i

/-- `θ₀ = (γ²/16) min{1, η/n}`. -/
noncomputable def theta0 (γ η : ℝ) (n : ℕ) : ℝ := γ ^ 2 / 16 * min 1 (η / n)

variable {z}

/-- The step in the form (4) of the paper: `w⁺ = (1-ρ) w + v(w)` with `ρ = η λ`. -/
lemma gdStep_eq (η lam : ℝ) (w : E) :
    gdStep z η lam w = (1 - η * lam) • w + v z η w := by
  unfold gdStep gradF v
  rw [smul_sub, smul_smul, smul_smul, sub_smul, one_smul, mul_one_div]
  abel

lemma P_eq_sum (η : ℝ) (w : E) : P z η w = η / n * ∑ i, sig ⟪z i, w⟫ := by
  unfold P G; ring

lemma G_pos (hn : 0 < n) (w : E) : 0 < G z w := by
  unfold G
  have : 0 < ∑ i : Fin n, sig ⟪z i, w⟫ :=
    Finset.sum_pos (fun i _ => sig_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  positivity

lemma G_lt_one (hn : 0 < n) (w : E) : G z w < 1 := by
  unfold G
  have : ∑ i : Fin n, sig ⟪z i, w⟫ < ∑ _i : Fin n, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ => sig_lt_one _)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, inv_mul_lt_iff₀ hn', mul_one]
  exact this

lemma P_pos (hn : 0 < n) {η : ℝ} (hη : 0 < η) (w : E) : 0 < P z η w :=
  mul_pos hη (G_pos hn w)

lemma P_lt (hn : 0 < n) {η : ℝ} (hη : 0 < η) (w : E) : P z η w < η := by
  unfold P
  have := G_lt_one (z := z) hn w
  nlinarith

/-- Each single weight is controlled by `P`: `s_k ≤ n P / η`. -/
lemma sig_le_nP (hn : 0 < n) {η : ℝ} (hη : 0 < η) (w : E) (k : Fin n) :
    sig ⟪z k, w⟫ ≤ n * P z η w / η := by
  rw [P_eq_sum]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : sig ⟪z k, w⟫ ≤ ∑ i, sig ⟪z i, w⟫ :=
    Finset.single_le_sum (f := fun i => sig ⟪z i, w⟫) (fun i _ => (sig_pos _).le)
      (Finset.mem_univ k)
  field_simp
  nlinarith

/-- `⟪z k, v⟫`-type sums: `⟪x, v(w)⟫ = (η/n) Σ s_i ⟪z i, x⟫`. -/
lemma inner_v (η : ℝ) (w x : E) :
    ⟪v z η w, x⟫ = η / n * ∑ i, sig ⟪z i, w⟫ * ⟪z i, x⟫ := by
  unfold v
  rw [real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]

/-- (F1), first part: `‖v(w)‖ ≤ P(w)`. -/
lemma norm_v_le (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η) (w : E) :
    ‖v z η w‖ ≤ P z η w := by
  rw [P_eq_sum]
  unfold v
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sig_pos _)]
  exact mul_le_of_le_one_right (sig_pos _).le (hz i)

/-- (F1), second part: `⟪v(w), e₁⟫ ≥ γ P(w)`. -/
lemma inner_v_e₁ {γ : ℝ} {e₁ : E} (hsep : ∀ i, γ ≤ ⟪z i, e₁⟫) {η : ℝ} (hη : 0 ≤ η)
    (w : E) : γ * P z η w ≤ ⟪v z η w, e₁⟫ := by
  rw [inner_v, P_eq_sum, mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm γ]
  exact mul_le_mul_of_nonneg_left (hsep i) (sig_pos _).le

/-- (F1), consequence: `‖v‖² ≥ γ² P²`. -/
lemma sq_le_norm_v_sq {γ : ℝ} {e₁ : E} (hγ : 0 ≤ γ) (he : ‖e₁‖ = 1)
    (hsep : ∀ i, γ ≤ ⟪z i, e₁⟫) {η : ℝ} (hη : 0 ≤ η) (hn : 0 < n) (w : E) :
    γ ^ 2 * P z η w ^ 2 ≤ ‖v z η w‖ ^ 2 := by
  have h1 := inner_v_e₁ hsep hη w
  have h2 : ⟪v z η w, e₁⟫ ≤ ‖v z η w‖ := by
    have := real_inner_le_norm (v z η w) e₁
    rwa [he, mul_one] at this
  have hP : 0 ≤ P z η w := mul_nonneg hη (G_pos hn w).le
  have : 0 ≤ γ * P z η w := mul_nonneg hγ hP
  nlinarith

/-- `γ ≤ 1` follows from Assumption 1. -/
lemma Separable.gamma_le_one {γ : ℝ} {e₁ : E} (h : Separable z γ e₁) : γ ≤ 1 := by
  have i : Fin n := ⟨0, h.n_pos⟩
  calc γ ≤ ⟪z i, e₁⟫ := h.sep i
    _ ≤ ‖z i‖ * ‖e₁‖ := real_inner_le_norm _ _
    _ ≤ 1 := by rw [h.e₁_norm, mul_one]; exact h.norm_le i

/-- Margins after one step: `⟪z k, w⁺⟫ = (1-ρ)⟪z k, w⟫ + ⟪z k, v⟫`. -/
lemma inner_gdStep (η lam : ℝ) (w : E) (k : Fin n) :
    ⟪z k, gdStep z η lam w⟫ = (1 - η * lam) * ⟪z k, w⟫ + ⟪z k, v z η w⟫ := by
  rw [gdStep_eq, inner_add_right, real_inner_smul_right]

/-- `|⟪z k, x⟫| ≤ ‖x‖`. -/
lemma abs_inner_z_le (hz : ∀ i, ‖z i‖ ≤ 1) (k : Fin n) (x : E) : |⟪z k, x⟫| ≤ ‖x‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hz k))

end LogReg
