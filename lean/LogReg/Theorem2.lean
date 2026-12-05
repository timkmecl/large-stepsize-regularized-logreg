/-
Theorem 2 of the paper (global convergence in two dimensions).

The proof follows Section 6: for `η < 1` the classical argument for smooth strongly convex
functions; for `1 ≤ η < n` Lemma 8 (d); for `η ≥ n` Lemma 9; then Lemma 6. The bounds
(K1)–(K4) and the condition of Lemma 8 (d) are derived from `λ ≤ λ₀` and
`η ≤ c_λ / (λ ln(1/λ))`, as in "Standing consequences of (3)".
-/
import LogReg.Lemma9

open Real Set Finset Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {z : Fin n → E}

/-! ### The classical case: `F` is `(1/4 + λ)`-smooth -/

lemma ell_dd_le_quarter (m : ℝ) : sig m * (1 - sig m) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (sig m - 1 / 2)]

/-- Descent for small stepsizes: if `η (1/4 + λ) ≤ 1`, then
`F(w⁺) ≤ F(w) - (η/2)‖∇F(w)‖²`. -/
theorem smooth_descent (hn : 0 < n) (hz : ∀ i, ‖z i‖ ≤ 1) {η lam : ℝ} (hη : 0 < η)
    (hηL : η * (1 / 4 + lam) ≤ 1) (w : E) :
    F z lam (gdStep z η lam w) ≤ F z lam w - η / 2 * ‖gradF z lam w‖ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set g := gradF z lam w with hg
  set d := gdStep z η lam w - w with hd
  have hdg : d = -(η • g) := by rw [hd, gdStep]; abel
  have hwd : gdStep z η lam w = w + d := by rw [hd]; abel
  have hterm : ∀ k, ell ⟪z k, gdStep z η lam w⟫ ≤ ell ⟪z k, w⟫ - sig ⟪z k, w⟫ * ⟪z k, d⟫
      + 1 / 8 * ‖d‖ ^ 2 := by
    intro k
    rw [hwd, inner_add_right]
    have key := taylor2_le (f := ell) (f' := fun x => -sig x)
      (f'' := fun x => sig x * (1 - sig x)) hasDerivAt_ell hasDerivAt_neg_sig
      (a := ⟪z k, w⟫) (b := ⟪z k, w⟫ + ⟪z k, d⟫) (M := 1 / 4)
      (fun u _ => ell_dd_le_quarter u)
    have e : ⟪z k, w⟫ + ⟪z k, d⟫ - ⟪z k, w⟫ = ⟪z k, d⟫ := by ring
    rw [e] at key
    have hsq : ⟪z k, d⟫ ^ 2 ≤ ‖d‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_z_le hz k d) 2
    nlinarith
  set q : E := (1 / n : ℝ) • ∑ i, sig ⟪z i, w⟫ • z i with hq
  have hqd : ⟪q, d⟫ = 1 / n * ∑ i, sig ⟪z i, w⟫ * ⟪z i, d⟫ := by
    rw [hq, real_inner_smul_left, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have hL : 1 / n * ∑ k, ell ⟪z k, gdStep z η lam w⟫ ≤ 1 / n * ∑ k, ell ⟪z k, w⟫
      - ⟪q, d⟫ + 1 / 8 * ‖d‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      hterm k) (by positivity : (0 : ℝ) ≤ 1 / n)
    rw [hqd]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have e : 1 / (n : ℝ) * (n * (1 / 8 * ‖d‖ ^ 2)) = 1 / 8 * ‖d‖ ^ 2 := by field_simp
    rw [mul_add, mul_sub, e] at h1
    linarith
  have hgd : ⟪g, d⟫ = lam * ⟪w, d⟫ - ⟪q, d⟫ := by
    rw [hg, gradF, inner_sub_left, real_inner_smul_left]
  have hgd2 : ⟪g, d⟫ = -η * ‖g‖ ^ 2 := by
    rw [hdg, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hd2 : ‖d‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [hdg, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]
  have hF : F z lam (gdStep z η lam w) ≤ F z lam w + ⟪g, d⟫ + (1 / 4 + lam) / 2 * ‖d‖ ^ 2 := by
    unfold F
    rw [hwd, norm_add_sq_real w d, hgd]
    rw [hwd] at hL
    nlinarith
  rw [hgd2, hd2] at hF
  have : (1 / 4 + lam) / 2 * (η ^ 2 * ‖g‖ ^ 2) ≤ η / 2 * ‖g‖ ^ 2 := by
    have e : (1 / 4 + lam) / 2 * (η ^ 2 * ‖g‖ ^ 2) = (η * (1 / 4 + lam)) * (η / 2 * ‖g‖ ^ 2) := by
      ring
    rw [e]
    have : 0 ≤ η / 2 * ‖g‖ ^ 2 := by positivity
    nlinarith
  linarith

/-! ### Constants -/

/-- `c₀ = γ⁴/256`. -/
noncomputable def c0 (γ : ℝ) : ℝ := γ ^ 4 / 256

/-- `c_λ = min{c₀, γ² ln(1/λ) / (4 K_*)}`. -/
noncomputable def clam (γ : ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  min (c0 γ) (γ ^ 2 * log (1 / lam) / (4 * Kstar γ n))

/-- The condition of Lemma 8 (d) for `1 ≤ η ≤ n`, from `λ ≤ (γ⁴/(512n))²` (proof of Theorem 2). -/
lemma lemma8d_condition {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hn1 : (1 : ℝ) ≤ n) {η lam : ℝ}
    (hlB : lam ≤ (γ ^ 4 / (512 * n)) ^ 2) (hη1 : 1 ≤ η) (hnη : η ≤ n) :
    lam * ((η + log (η / (γ ^ 2 * η / (16 * n)))) / γ + η) ^ 2 ≤ γ ^ 2 * η / (16 * n) / 2 := by
  have hn : (0 : ℝ) < n := by linarith
  have hη : 0 < η := by linarith
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hγ4 : γ ^ 4 ≤ 1 := by nlinarith
  set L := log (η / (γ ^ 2 * η / (16 * n))) with hL
  have hLe : L = log (16 * n) + log (1 / γ ^ 2) := by
    rw [hL, ← log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hL16 : 0 ≤ log (16 * n) := log_nonneg (by linarith)
  have hLg : 0 ≤ log (1 / γ ^ 2) := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hL0 : 0 ≤ L := by rw [hLe]; linarith
  -- γ² L ≤ 8 √n
  have hsq : log (16 * n) ≤ 8 * sqrt n - 2 := by
    have hs : 0 < sqrt (16 * n) := sqrt_pos.2 (by positivity)
    have h1 : log (16 * n) = 2 * log (sqrt (16 * n)) := by
      rw [log_sqrt (by positivity)]; ring
    have h2 := log_le_sub_one_of_pos hs
    have h3 : sqrt (16 * n) = 4 * sqrt n := by
      rw [sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    linarith
  have hγL : γ ^ 2 * log (1 / γ ^ 2) ≤ 1 := by
    have h1 := log_le_sub_one_of_pos (by positivity : 0 < 1 / γ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ γ ^ 2)
    have e : γ ^ 2 * (1 / γ ^ 2 - 1) = 1 - γ ^ 2 := by field_simp
    have : 0 ≤ γ ^ 2 := by positivity
    linarith
  have hγL2 : γ ^ 2 * L ≤ 8 * sqrt n := by
    rw [hLe, mul_add]
    have : γ ^ 2 * log (16 * n) ≤ log (16 * n) := mul_le_of_le_one_left hL16 hγ2
    linarith
  have hL2 : γ ^ 4 * L ^ 2 ≤ 64 * n := by
    have h0 : 0 ≤ γ ^ 2 * L := by positivity
    have := pow_le_pow_left₀ h0 hγL2 2
    have e1 : (γ ^ 2 * L) ^ 2 = γ ^ 4 * L ^ 2 := by ring
    have e2 : (8 * sqrt n) ^ 2 = 64 * n := by rw [mul_pow, sq_sqrt hn.le]; norm_num
    linarith
  -- X = (η + L)/γ + η, γ X ≤ 2η + L, γ⁶ X² ≤ 136 n η
  set X := (η + L) / γ + η with hX
  have hγX : γ * X ≤ 2 * η + L := by
    rw [hX, mul_add, mul_div_cancel₀ _ hγ.ne']
    have : γ * η ≤ η := mul_le_of_le_one_left hη.le hγ1
    linarith
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hX2 : γ ^ 6 * X ^ 2 ≤ 136 * n * η := by
    have h1 : (γ * X) ^ 2 ≤ (2 * η + L) ^ 2 := pow_le_pow_left₀ (by positivity) hγX 2
    have h2 : (2 * η + L) ^ 2 ≤ 8 * η ^ 2 + 2 * L ^ 2 := by nlinarith [sq_nonneg (2 * η - L)]
    have h3 : γ ^ 4 * (γ * X) ^ 2 ≤ γ ^ 4 * (8 * η ^ 2 + 2 * L ^ 2) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have h4 : γ ^ 4 * (8 * η ^ 2) ≤ 8 * n * η := by
      have h41 : η ^ 2 ≤ n * η := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hnη hη.le
      have h42 : γ ^ 4 * (8 * η ^ 2) ≤ 8 * η ^ 2 :=
        mul_le_of_le_one_left (by positivity) hγ4
      linarith
    have h5 : 128 * (n : ℝ) ≤ 128 * n * η := by
      have := mul_le_mul_of_nonneg_left hη1 (by positivity : (0 : ℝ) ≤ 128 * n)
      linarith
    have e : γ ^ 4 * (γ * X) ^ 2 = γ ^ 6 * X ^ 2 := by ring
    have e2 : γ ^ 4 * (8 * η ^ 2 + 2 * L ^ 2) = γ ^ 4 * (8 * η ^ 2) + 2 * (γ ^ 4 * L ^ 2) := by
      ring
    linarith
  -- λ (512 n)² ≤ γ⁸
  have hlam8 : lam * (512 * n) ^ 2 ≤ γ ^ 8 := by
    have := mul_le_mul_of_nonneg_right hlB (by positivity : (0 : ℝ) ≤ (512 * n) ^ 2)
    have e : (γ ^ 4 / (512 * n)) ^ 2 * (512 * n) ^ 2 = γ ^ 8 := by field_simp
    linarith
  -- conclude λ X² ≤ γ² η / (32 n)
  rw [show γ ^ 2 * η / (16 * n) / 2 = γ ^ 2 * η / (32 * n) by ring,
    le_div_iff₀ (by positivity)]
  have hX2' : X ^ 2 ≥ 0 := sq_nonneg X
  have key : (lam * X ^ 2 * (32 * n)) * (8192 * n * γ ^ 6) ≤
      (γ ^ 2 * η) * (8192 * n * γ ^ 6) := by
    have e : (lam * X ^ 2 * (32 * n)) * (8192 * n * γ ^ 6) =
        (lam * (512 * n) ^ 2) * (γ ^ 6 * X ^ 2) := by ring
    rw [e]
    calc (lam * (512 * n) ^ 2) * (γ ^ 6 * X ^ 2) ≤ γ ^ 8 * (136 * n * η) :=
          mul_le_mul hlam8 hX2 (by positivity) (by positivity)
      _ ≤ (γ ^ 2 * η) * (8192 * n * γ ^ 6) := by
          have : γ ^ 8 * (136 * n * η) ≤ γ ^ 8 * (8192 * n * η) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          have e : (γ ^ 2 * η) * (8192 * n * γ ^ 6) = γ ^ 8 * (8192 * n * η) := by ring
          linarith
  exact le_of_mul_le_mul_right key (by positivity)


/-! ### Theorem 2 -/

/-- **Standing consequences of (3).** For `0 < λ ≤ λ₀` and `0 < η ≤ c_λ/(λ ln(1/λ))`:
`ρ ≤ 1`, (K1), (K2), (K4), and (K3) when `η ≥ n`. -/
theorem standing {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁) {η lam : ℝ}
    (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hη : 0 < η)
    (hηmax : η ≤ clam γ n lam / (lam * log (1 / lam))) :
    η * lam ≤ 1 ∧
    η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)) ∧
    η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16 ∧
    η * lam * log (16 / γ ^ 2) ≤ log 2 ∧
    ((n : ℝ) ≤ η → η * lam * Kstar γ n ≤ γ ^ 2 / 4) := by
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hγ4 : γ ^ 4 ≤ 1 := by nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hd.n_pos
  -- `λ` is small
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
  -- `c = ηλΛ ≤ c_λ ≤ c₀`
  set c := η * lam * Λ with hc
  have hcl : c ≤ clam γ n lam := by
    rw [le_div_iff₀ (by positivity)] at hηmax
    rw [hc]; linarith
  have hc0 : c ≤ γ ^ 4 / 256 := hcl.trans (min_le_left _ _)
  have hcK : c ≤ γ ^ 2 * Λ / (4 * Kstar γ n) := hcl.trans (min_le_right _ _)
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
  have hθpos : 0 < θ := theta0_pos hd (by linarith)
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
      -- λΛ ≤ 2√λ ≤ γ⁴/(256 n)
      set u := sqrt lam with hu
      have hu0 : 0 < u := sqrt_pos.2 hlam
      have hul : u * u = lam := mul_self_sqrt hlam.le
      have hΛu : Λ = 2 * log (1 / u) := by
        rw [hΛ, ← hul, show 1 / (u * u) = (1 / u) ^ 2 by ring, log_pow]; norm_num
      have hlog : log (1 / u) ≤ 1 / u := by
        have := log_le_sub_one_of_pos (by positivity : 0 < 1 / u); linarith
      have hlΛ : lam * Λ ≤ 2 * u := by
        rw [hΛu, ← hul]
        have : u * log (1 / u) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlog hu0.le
          rwa [mul_one_div_cancel hu0.ne'] at this
        nlinarith
      have hux : u ≤ γ ^ 4 / (512 * n) := by
        rw [hu]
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
  have hKs : 0 < Kstar γ n := by
    unfold Kstar
    have : 0 ≤ log (2 * n) := log_nonneg (by linarith)
    positivity
  refine ⟨hρ1, hK1, hK2, hK4, fun hnη => ?_⟩
  have hK3 : ρ * Kstar γ n ≤ γ ^ 2 / 4 := by
    have : c * Kstar γ n ≤ γ ^ 2 * Λ / 4 := by
      rw [le_div_iff₀ (by positivity)] at hcK
      linarith
    have : ρ * Kstar γ n * Λ ≤ γ ^ 2 / 4 * Λ := by
      have e : ρ * Kstar γ n * Λ = c * Kstar γ n := by rw [hc]; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right this hΛ0
  exact hK3

/-- **Theorem 2 (Global convergence in two dimensions).** Let the data in `ℝ²` satisfy
Assumption 1, let `0 < λ ≤ λ₀` and `0 < η ≤ c_λ / (λ ln(1/λ))`. For every `w₀ ∈ ℝ²` the
GD iterates converge to the minimizer `w_λ` of `F`, and there is a time `t₀` after which
`F(w_t)` is non-increasing. -/
theorem theorem2 {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁) {η lam : ℝ}
    (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n) (hη : 0 < η)
    (hηmax : η ≤ clam γ n lam / (lam * log (1 / lam)))
    (w : ℕ → E2) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ wstar : E2, (∀ y, F z lam wstar ≤ F z lam y) ∧ Tendsto w atTop (𝓝 wstar) ∧
      ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → F z lam (w (t + 1)) ≤ F z lam (w t) := by
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hγ4 : γ ^ 4 ≤ 1 := by nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hd.n_pos
  -- `λ` is small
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
  -- `c = ηλΛ ≤ c_λ ≤ c₀`
  set c := η * lam * Λ with hc
  have hcl : c ≤ clam γ n lam := by
    rw [le_div_iff₀ (by positivity)] at hηmax
    rw [hc]; linarith
  have hc0 : c ≤ γ ^ 4 / 256 := hcl.trans (min_le_left _ _)
  have hcK : c ≤ γ ^ 2 * Λ / (4 * Kstar γ n) := hcl.trans (min_le_right _ _)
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
  -- the three cases
  rcases lt_or_ge η 1 with hη1 | hη1
  · -- η < 1: classical
    have hdesc : ∀ t, 0 ≤ t → F z lam (w (t + 1)) ≤
        F z lam (w t) - η / 2 * ‖gradF z lam (w t)‖ ^ 2 := by
      intro t _
      rw [hw]
      exact smooth_descent hd.n_pos hd.norm_le hη (by nlinarith) (w t)
    obtain ⟨hmono, -, hconv⟩ := converges_of_descent hη hlam hρ1 w 0 hdesc
    obtain ⟨ws, hws, hlim⟩ := hconv
    exact ⟨ws, hws, hlim, 0, hmono⟩
  -- η ≥ 1: the bounds (K1)–(K4)
  set θ := theta0 γ η n with hθdef
  obtain ⟨-, hK1, hK2, hK4, hK3⟩ := standing hd hlam hlam0 hη hηmax
  -- entry into the stable set
  have hentry : ∃ t₀, P z η (w t₀) ≤ θ := by
    rcases le_total (n : ℝ) η with hnη | hnη
    · -- η ≥ n: Lemma 9, which also needs (K3)
      exact lemma9 hd hnη hlam hlam0 hK1 hK2 (hK3 hnη) w hw
    · -- 1 ≤ η < n: Lemma 8 (d)
      have hθe : θ = γ ^ 2 * η / (16 * n) := by
        rw [hθdef, theta0, min_eq_right (by rw [div_le_one hn]; exact hnη)]; field_simp
      have hcond : lam * ((η + log (η / theta0 γ η n)) / γ + η) ^ 2 ≤ theta0 γ η n / 2 := by
        rw [← hθdef, hθe]; exact lemma8d_condition hγ hγ1 hn1 hlB hη1 hnη
      obtain ⟨t, -, ht⟩ := lemma8_moderate hd hη1 hlam.le hcond w hw
      exact ⟨t, ht⟩
  -- Lemma 6
  obtain ⟨t₀, ht₀⟩ := hentry
  have := lemma6_trajectory hd hη1 hlam hK1 hK2 hK4 w hw t₀ ht₀
  obtain ⟨-, hmono, -, ws, hws, hlim⟩ := this
  exact ⟨ws, hws, hlim, t₀, hmono⟩

end LogReg
