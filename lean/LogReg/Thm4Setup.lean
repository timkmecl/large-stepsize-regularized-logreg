/-
Section 7.4: tools for the proofs of Theorem 4 and Corollary 5.

* `standing_gen`: (K1), (K2), (K4) and `ρ ≤ 1` in any inner product space, from `λ ≤ λ₀`
  and `c = ηλ ln(1/λ) ≤ c₀` (the paper's hypothesis `ηλΛ^k ≤ c♯_r ≤ c₀` gives this).
* The reduction to the span `V` of the data (proof of Theorem 4): `P_V` maps GD steps to GD
  steps (`gdStep_starProj`), and `P(P_V w) = P(w)` (`P_starProj`).
* `sep_proj`: the normalized projection of `e₁` onto `V` separates the data with the same
  margin and lies in `V`. This replaces the maximality of `γ` that the paper uses to get
  `e₁ ∈ V`.
* Small analytic facts: `log y ≤ 2√y`, and `P(w) ≤ η e^{-M}` when all margins are `≥ M`.
-/
import LogReg.Lemma12
import LogReg.Theorem2

open Real Set Finset Module Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- **Standing consequences in any dimension.** For `0 < λ ≤ λ₀`, `η > 0` and
`c = ηλ ln(1/λ) ≤ c₀`: `ρ ≤ 1`, (K1), (K2) and (K4). -/
theorem standing_gen {z : Fin n → E} {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) {η lam : ℝ}
    (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hη : 0 < η)
    (hc0 : η * lam * log (1 / lam) ≤ c0 γ) :
    η * lam ≤ 1 ∧
    η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)) ∧
    η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16 ∧
    η * lam * log (16 / γ ^ 2) ≤ log 2 := by
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hγ4 : γ ^ 4 ≤ 1 := by nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hd.n_pos
  have hlA : lam ≤ γ ^ 2 / (32 * n) := hlam0.trans (min_le_left _ _)
  have hlB : lam ≤ (γ ^ 4 / (512 * n)) ^ 2 := hlam0.trans (min_le_right _ _)
  have hl32 : lam ≤ γ ^ 2 / 32 :=
    hlA.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have hlsmall : lam ≤ 1 / 32 := hl32.trans (by linarith)
  set Λ := log (1 / lam) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, le_log_iff_exp_le (by positivity)]
    have : (32 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
    linarith [exp_one_lt_d9]
  have hΛ0 : 0 < Λ := by linarith
  set c := η * lam * Λ with hc
  have hc0' : c ≤ γ ^ 4 / 256 := hc0
  set ρ := η * lam with hρ
  have hρ0 : 0 < ρ := mul_pos hη hlam
  have hρc : ρ ≤ c := by rw [hc]; nlinarith
  have hc1 : c ≤ 1 / 256 := by nlinarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hηl : η ≤ 1 / lam := by rw [le_div_iff₀ hlam]; linarith
  have hnl : (n : ℝ) ≤ 1 / lam := by
    rw [le_div_iff₀ hlam]
    have := mul_le_mul_of_nonneg_left hlA hn.le
    have e : (n : ℝ) * (γ ^ 2 / (32 * n)) = γ ^ 2 / 32 := by field_simp
    nlinarith
  have h32l : 32 / γ ^ 2 ≤ 1 / lam := by
    rw [div_le_div_iff₀ (by positivity) hlam]; linarith [mul_comm (32 : ℝ) lam]
  set θ := theta0 γ η n with hθdef
  have hθpos : 0 < θ := theta0_pos hd hη
  have hK1 : ρ * log (2 * η / θ) ≤ 2 * c := by
    have hle : 2 * η / θ ≤ (1 / lam) ^ 2 := by
      rcases le_total (n : ℝ) η with hnη | hnη
      · have : θ = γ ^ 2 / 16 := by
          rw [hθdef, theta0, min_eq_left (by rw [le_div_iff₀ hn]; linarith), mul_one]
        rw [this]
        calc 2 * η / (γ ^ 2 / 16) = 32 / γ ^ 2 * η := by field_simp; ring
          _ ≤ (1 / lam) * (1 / lam) := mul_le_mul h32l hηl (by linarith) (by positivity)
          _ = (1 / lam) ^ 2 := by ring
      · have : θ = γ ^ 2 / 16 * (η / n) := by
          rw [hθdef, theta0, min_eq_right (by rw [div_le_one hn]; exact hnη)]
        rw [this]
        calc 2 * η / (γ ^ 2 / 16 * (η / n)) = 32 / γ ^ 2 * n := by field_simp; ring
          _ ≤ (1 / lam) * (1 / lam) := mul_le_mul h32l hnl hn.le (by positivity)
          _ = (1 / lam) ^ 2 := by ring
    have : log (2 * η / θ) ≤ 2 * Λ := by
      calc log (2 * η / θ) ≤ log ((1 / lam) ^ 2) := log_le_log (by positivity) hle
        _ = 2 * Λ := by rw [log_pow, hΛ]; push_cast; ring
    have := mul_le_mul_of_nonneg_left this hρ0.le
    rw [hc]; linarith
  have hK2 : c ≤ γ ^ 2 * θ / 16 := by
    rcases le_total (n : ℝ) η with hnη | hnη
    · have : θ = γ ^ 2 / 16 := by
        rw [hθdef, theta0, min_eq_left (by rw [le_div_iff₀ hn]; linarith), mul_one]
      rw [this]; nlinarith
    · have hθe : θ = γ ^ 2 / 16 * (η / n) := by
        rw [hθdef, theta0, min_eq_right (by rw [div_le_one hn]; exact hnη)]
      have hlΛ : lam * Λ ≤ 2 * sqrt lam := lam_log_le_two_sqrt hlam
      have hux : sqrt lam ≤ γ ^ 4 / (512 * n) := by
        calc sqrt lam ≤ sqrt ((γ ^ 4 / (512 * n)) ^ 2) := sqrt_le_sqrt hlB
          _ = γ ^ 4 / (512 * n) := sqrt_sq (by positivity)
      have : lam * Λ ≤ γ ^ 4 / (256 * n) := by
        have : 2 * (γ ^ 4 / (512 * n)) = γ ^ 4 / (256 * n) := by field_simp; ring
        linarith
      rw [hθe, hc]
      have e : γ ^ 2 * (γ ^ 2 / 16 * (η / n)) / 16 = η * (γ ^ 4 / (256 * n)) := by
        field_simp; ring
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left this hη.le
  have hK4 : ρ * log (16 / γ ^ 2) ≤ log 2 := by
    have h1 : log (16 / γ ^ 2) ≤ Λ := by
      rw [hΛ]
      apply log_le_log (by positivity)
      refine le_trans ?_ h32l
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have := mul_le_mul_of_nonneg_left h1 hρ0.le
    have : ρ * Λ = c := by rw [hc]
    have := log_two_gt_d9
    linarith
  exact ⟨hρ1, hK1, hK2, hK4⟩

/-- `ln y ≤ 2√y`. -/
lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : log y ≤ 2 * sqrt y := by
  have hs : 0 < sqrt y := sqrt_pos.2 hy
  have h1 : log y = 2 * log (sqrt y) := by rw [log_sqrt hy.le]; ring
  have h2 := log_le_sub_one_of_pos hs
  linarith

section data

variable {z : Fin n → E}

/-- If all margins are at least `M`, then `P(w) ≤ η e^{-M}`. -/
lemma P_le_of_margins (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η) {w : E} {M : ℝ}
    (h : ∀ i, M ≤ ⟪z i, w⟫) : P z η w ≤ η * exp (-M) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [P_eq_sum]
  have : ∑ i, sig ⟪z i, w⟫ ≤ n * exp (-M) := by
    calc ∑ i, sig ⟪z i, w⟫ ≤ ∑ _i : Fin n, exp (-M) :=
          Finset.sum_le_sum fun i _ => (sig_le_exp_neg _).trans (exp_le_exp.2 (by linarith [h i]))
      _ = n * exp (-M) := by simp
  calc η / n * ∑ i, sig ⟪z i, w⟫ ≤ η / n * (n * exp (-M)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = η * exp (-M) := by field_simp

/-! ### The span of the data -/

/-- The span `V = span{z_i}`. -/
abbrev dataSpan (z : Fin n → E) : Submodule ℝ E := Submodule.span ℝ (Set.range z)

instance (z : Fin n → E) : FiniteDimensional ℝ (dataSpan z) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

lemma z_mem_span (i : Fin n) : z i ∈ dataSpan z := Submodule.subset_span (Set.mem_range_self i)

lemma inner_z_starProj (w : E) (i : Fin n) :
    ⟪z i, (dataSpan z).starProjection w⟫ = ⟪z i, w⟫ := by
  rw [← Submodule.inner_starProjection_left_eq_right,
    (Submodule.starProjection_eq_self_iff).2 (z_mem_span i)]

lemma P_starProj (η : ℝ) (w : E) : P z η ((dataSpan z).starProjection w) = P z η w := by
  simp only [P_eq_sum, inner_z_starProj]

lemma v_starProj (η : ℝ) (w : E) : v z η ((dataSpan z).starProjection w) = v z η w := by
  unfold v; simp only [inner_z_starProj]

lemma v_mem_span (η : ℝ) (w : E) : v z η w ∈ dataSpan z :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (z_mem_span i))

/-- `P_V` maps a GD step to a GD step. -/
lemma gdStep_starProj (η lam : ℝ) (w : E) :
    (dataSpan z).starProjection (gdStep z η lam w) = gdStep z η lam ((dataSpan z).starProjection w) := by
  rw [gdStep_eq, gdStep_eq, map_add, map_smul, v_starProj,
    (Submodule.starProjection_eq_self_iff).2 (v_mem_span η w)]

/-- Reduction to the span: `P_V w_t` is the GD trajectory from `P_V w₀`. -/
lemma traj_starProj {η lam : ℝ} {w : ℕ → E} (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (t : ℕ) :
    (dataSpan z).starProjection (w (t + 1)) =
      gdStep z η lam ((dataSpan z).starProjection (w t)) := by
  rw [hw, gdStep_starProj]

/-- The normalized projection of `e₁` onto `V` separates the data with margin `γ` and lies
in `V`. -/
lemma sep_proj {γ : ℝ} {e₁ : E} (hd : Separable z γ e₁) :
    Separable z γ (‖(dataSpan z).starProjection e₁‖⁻¹ • (dataSpan z).starProjection e₁) ∧
      ‖(dataSpan z).starProjection e₁‖⁻¹ • (dataSpan z).starProjection e₁ ∈ dataSpan z := by
  set u := (dataSpan z).starProjection e₁ with hu
  have i0 : Fin n := ⟨0, hd.n_pos⟩
  have hγ := hd.gamma_pos
  have hne : u ≠ 0 := by
    intro h0
    have := hd.sep i0
    rw [← inner_z_starProj, ← hu, h0, inner_zero_right] at this
    linarith
  have hn := norm_pos_iff.2 hne
  have hle : ‖u‖ ≤ 1 := (Submodule.norm_starProjection_apply_le _ _).trans hd.e₁_norm.le
  refine ⟨⟨hd.n_pos, hd.norm_le, hγ, ?_, fun i => ?_⟩, Submodule.smul_mem _ _
    (Submodule.starProjection_apply_mem _ _)⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_right, hu, inner_z_starProj]
    have h1 := hd.sep i
    have : 1 ≤ ‖u‖⁻¹ := (one_le_inv₀ hn).2 hle
    nlinarith

end data

end LogReg
