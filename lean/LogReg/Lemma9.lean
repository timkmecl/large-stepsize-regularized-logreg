/-
Lemma 9 of the paper (entry into the stable set in two dimensions): the counting argument
(Steps 1, 5 and 7), and the statement for `d = 2` as in the paper.
-/
import LogReg.Wedge

open Real Set Finset Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {z : Fin n → E}

namespace WedgeHyp

variable {γ : ℝ} {e₁ e₂ : E} {η lam θ : ℝ} (h : WedgeHyp z γ e₁ e₂ η lam θ)
include h

/-- **Lemma 9 (abstract form).** Every GD trajectory enters `{P ≤ θ₀}`. -/
theorem entry (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ t, P z η (w t) ≤ θ := by
  classical
  by_contra hcon
  push Not at hcon
  have hρ := h.rho_pos
  have hρ1 := h.rho_le
  have hA := h.A_pos
  have hγ := h.gamma_pos
  have hγ2 := h.gamma_sq_le_one
  set ρ := η * lam with hρdef
  set a : ℕ → ℝ := fun t => ⟪w t, e₁⟫ with hadef
  -- Step 1: `a_t ≥ A` eventually
  have hastep : ∀ t, (1 - ρ) * a t + γ * θ ≤ a (t + 1) := by
    intro t
    simp only [hadef]; rw [hw]
    have := h.a_step (w t)
    have : γ * θ ≤ γ * P z η (w t) := mul_le_mul_of_nonneg_left (hcon t).le hγ.le
    linarith
  have hast' : ∀ t, (1 - ρ) * a t ≤ a (t + 1) := by
    intro t; simp only [hadef]; rw [hw]; exact h.a_step' (w t)
  have hAρ : 2 * h.A * ρ = γ * θ := by unfold A; rw [← hρdef]; field_simp
  set ell : ℕ → ℝ := fun t => 2 * h.A + (1 - ρ) ^ t * (a 0 - 2 * h.A) with hell
  have hal : ∀ t, ell t ≤ a t := by
    intro t
    induction t with
    | zero => simp [hell]
    | succ t ih =>
      have := hastep t
      have : (1 - ρ) * ell t ≤ (1 - ρ) * a t := mul_le_mul_of_nonneg_left ih (by linarith)
      simp only [hell] at *
      rw [pow_succ]
      nlinarith
  have hlim : Tendsto ell atTop (𝓝 (2 * h.A)) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ρ)
      (by linarith)).mul_const (a 0 - 2 * h.A)).const_add (2 * h.A)
    simpa [hell] using this
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds
    (by linarith : h.A < 2 * h.A)))
  have haA : ∀ t, T1 ≤ t → h.A ≤ a t := fun t ht => ((hT1 t ht).le.trans (hal t))
  have ha0 : ∀ t, T1 ≤ t → 0 ≤ a t := fun t ht => hA.le.trans (haA t ht)
  -- Step 2: the wedge sign
  set sg : ℕ → ℝ := fun t => if inW γ e₁ e₂ 1 (w t) then 1 else -1 with hsgdef
  have hsgv : ∀ t, sg t = 1 ∨ sg t = -1 := by
    intro t; simp only [hsgdef]; split_ifs <;> simp
  have hsg : ∀ t, T1 ≤ t → inW γ e₁ e₂ (sg t) (w t) := by
    intro t ht
    simp only [hsgdef]
    split_ifs with h1
    · exact h1
    · exact (h.wedge (w t) (haA t ht) (hcon t)).resolve_left h1
  -- Step 4 iterated: during a stay the potential grows by one per step
  set U : ℝ := 32 * (1 + log (2 * n)) / γ ^ 4 with hU
  have hpsiU : ∀ t, T1 ≤ t → psi h.D h.B (mmin z (w t)) ≤ U := fun t ht =>
    h.psi_upper (w t) (hcon t)
  have hstay : ∀ t₀, T1 ≤ t₀ → ∀ L : ℕ, (∀ j ≤ L, sg (t₀ + j) = sg t₀) →
      psi h.D h.B (mmin z (w t₀)) + L ≤ psi h.D h.B (mmin z (w (t₀ + L))) := by
    intro t₀ ht₀ L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro hj
      have ih' := ih fun j hjL => hj j (by omega)
      have e1 : sg (t₀ + L) = sg t₀ := hj L (by omega)
      have e2 : sg (t₀ + (L + 1)) = sg t₀ := hj (L + 1) le_rfl
      have hW := hsg (t₀ + L) (by omega)
      have hW' := hsg (t₀ + (L + 1)) (by omega)
      rw [e1] at hW
      rw [e2, show t₀ + (L + 1) = t₀ + L + 1 by ring, hw] at hW'
      have hstep := h.psi_step (hsgv t₀) (w (t₀ + L)) (haA _ (by omega))
        (by rw [← hw]; exact haA _ (by omega)) (hcon _) (by rw [← hw]; exact hcon _) hW hW'
      rw [← hw] at hstep
      rw [show t₀ + (L + 1) = t₀ + L + 1 by ring]
      push_cast
      linarith
  -- jumps: `J r` means a jump from time `r` to time `r + 1`
  set J : ℕ → Prop := fun r => T1 ≤ r ∧ sg (r + 1) ≠ sg r with hJ
  have hJneg : ∀ r, J r → sg (r + 1) = -sg r := by
    intro r ⟨_, hne⟩
    rcases hsgv r with h1 | h1 <;> rcases hsgv (r + 1) with h2 | h2 <;>
      rw [h1, h2] at hne ⊢ <;> first | exact absurd rfl hne | norm_num
  -- Step 5 (i): there is a first jump
  have hfirst : ∃ r, J r := by
    by_contra hno
    push Not at hno
    have hconst : ∀ j, sg (T1 + j) = sg T1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        by_contra hne
        exact hno (T1 + j) ⟨by omega, by rw [← add_assoc] at hne; rwa [ih]⟩
    set L := ⌈U - psi h.D h.B (mmin z (w T1))⌉₊ + 1 with hL
    have h1 := hstay T1 le_rfl L fun j _ => hconst j
    have h2 := hpsiU (T1 + L) (by omega)
    have h3 : U - psi h.D h.B (mmin z (w T1)) < L := by
      rw [hL]; push_cast; linarith [Nat.le_ceil (U - psi h.D h.B (mmin z (w T1)))]
    linarith
  -- Step 5 (ii): after a jump, the next one comes within `M ≤ K_* - 1` steps
  set M : ℕ := ⌊Kstar γ n - 2⌋₊ + 1 with hM
  have hKs := h.Kstar_ge
  have hMK : (M : ℝ) ≤ Kstar γ n - 1 := by
    rw [hM]; push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ Kstar γ n - 2)]
  have hMgt : Kstar γ n - 2 < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hDη : η / h.D = 4 * n / γ ^ 2 := by
    unfold D; have := h.eta_pos; have := h.n_pos'; field_simp
  have hnext : ∀ r, J r → ∃ r', J r' ∧ r < r' ∧ r' ≤ r + M := by
    intro r hr
    by_contra hno
    push Not at hno
    have hconst : ∀ j ≤ M, sg (r + 1 + j) = sg (r + 1) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have ih := ih (by omega)
        by_contra hne
        have := hno (r + 1 + j) ⟨by omega, by rw [← add_assoc] at hne; rwa [ih]⟩ (by omega)
        omega
    have h1 := hstay (r + 1) (by omega) M hconst
    have h2 := hpsiU (r + 1 + M) (by omega)
    -- `m_min ≥ -η` at the start of the stay
    have hjs : -η ≤ mmin z (w (r + 1)) := by
      have hW := hsg r hr.1
      have hW' := hsg (r + 1) (by omega)
      rw [hJneg r hr] at hW'
      rw [hw] at hW' ⊢
      have hσ : -sg r = 1 ∨ -sg r = -1 := by rcases hsgv r with h | h <;> simp [h]
      have hW2 : inW γ e₁ e₂ (-(-sg r)) (w r) := by rwa [neg_neg]
      exact h.jump_start hσ (w r) (haA r hr.1) (by rw [← hw]; exact haA _ (by omega))
        (by rw [← hw]; exact hcon _) hW2 hW'
    have h3 := psi_ge h.D_pos h.B_pos h.B_lt_D h.eta_pos.le hjs
    rw [show -η / h.D = -(η / h.D) by ring, hDη] at h3
    have : (M : ℝ) ≤ Kstar γ n - 2 := by
      unfold Kstar; rw [hU] at h2; linarith
    linarith
  -- Step 6/7: growth of `a` from one jump to the next
  have hpow : ∀ s k, (1 - ρ) ^ k * a s ≤ a (s + k) := by
    intro s k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hast' (s + k)
      have : (1 - ρ) * ((1 - ρ) ^ k * a s) ≤ (1 - ρ) * a (s + k) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      rw [pow_succ, show s + (k + 1) = s + k + 1 by ring]
      nlinarith
  have hjumpa : ∀ r, J r → (1 - ρ) * (1 + γ ^ 2) * a r ≤ a (r + 1) ∧ a (r + 1) ≤ 2 * η / γ := by
    intro r hr
    have hW := hsg r hr.1
    have hW' := hsg (r + 1) (by omega)
    rw [hJneg r hr, hw] at hW'
    have := h.jump (hsgv r) (w r) (ha0 r hr.1) hW hW'
    simp only [hadef]; rw [hw]; exact this
  have hgrow : ∀ r, J r → ∃ r', J r' ∧ (1 + γ ^ 2 / 2) * a (r + 1) ≤ a (r' + 1) := by
    intro r hr
    obtain ⟨r', hr', hlt, hle⟩ := hnext r hr
    refine ⟨r', hr', ?_⟩
    have h1 := (hjumpa r' hr').1
    obtain ⟨k, hk⟩ : ∃ k, r' = r + 1 + k := ⟨r' - (r + 1), by omega⟩
    have h2 := hpow (r + 1) k
    rw [← hk] at h2
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ M := by push_cast; exact_mod_cast (by omega : k + 1 ≤ M)
    have hBern : 1 - (k + 1 : ℕ) * ρ ≤ (1 - ρ) ^ (k + 1) := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ρ) (k + 1)
      rw [← sub_eq_add_neg] at this
      push_cast at this ⊢; linarith
    have hkρ : ((k + 1 : ℕ) : ℝ) * ρ ≤ γ ^ 2 / 4 := by
      have := h.K3
      have : ((k + 1 : ℕ) : ℝ) * ρ ≤ Kstar γ n * ρ :=
        mul_le_mul_of_nonneg_right (hk1.trans (by linarith)) hρ.le
      linarith
    have ha1 : 0 ≤ a (r + 1) := ha0 (r + 1) (by have := hr.1; omega)
    have hchain : (1 + γ ^ 2) * ((1 - ρ) ^ (k + 1)) * a (r + 1) ≤ a (r' + 1) := by
      have : (1 - ρ) * (1 + γ ^ 2) * ((1 - ρ) ^ k * a (r + 1)) ≤
          (1 - ρ) * (1 + γ ^ 2) * a r' :=
        mul_le_mul_of_nonneg_left h2 (by nlinarith)
      calc (1 + γ ^ 2) * ((1 - ρ) ^ (k + 1)) * a (r + 1)
          = (1 - ρ) * (1 + γ ^ 2) * ((1 - ρ) ^ k * a (r + 1)) := by ring
        _ ≤ (1 - ρ) * (1 + γ ^ 2) * a r' := this
        _ ≤ a (r' + 1) := h1
    have h3 : (1 + γ ^ 2 / 2) ≤ (1 + γ ^ 2) * (1 - (k + 1 : ℕ) * ρ) := by nlinarith
    have h4 : (1 + γ ^ 2) * (1 - (k + 1 : ℕ) * ρ) ≤ (1 + γ ^ 2) * ((1 - ρ) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hBern (by positivity)
    have := mul_le_mul_of_nonneg_right (h3.trans h4) ha1
    linarith
  -- iterate
  have hiter : ∀ j : ℕ, ∃ r, J r ∧ (1 + γ ^ 2 / 2) ^ j * h.A ≤ a (r + 1) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨r, hr⟩ := hfirst
      exact ⟨r, hr, by simpa using haA (r + 1) (by have := hr.1; omega)⟩
    | succ j ih =>
      obtain ⟨r, hr, hra⟩ := ih
      obtain ⟨r', hr', hra'⟩ := hgrow r hr
      refine ⟨r', hr', ?_⟩
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left hra (by positivity : (0 : ℝ) ≤ 1 + γ ^ 2 / 2)
      nlinarith
  -- contradiction with the cap `a ≤ 2η/γ`
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * η / γ / h.A)
    (by linarith [(by positivity : (0 : ℝ) < γ ^ 2 / 2)] : (1 : ℝ) < 1 + γ ^ 2 / 2)
  obtain ⟨r, hr, hra⟩ := hiter j
  have hcap := (hjumpa r hr).2
  have : 2 * η / γ < (1 + γ ^ 2 / 2) ^ j * h.A := by
    rwa [div_lt_iff₀ hA] at hj
  linarith

end WedgeHyp

/-! ### Lemma 9 for `d = 2`, as stated in the paper -/

/-- The plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The unit vector orthogonal to `e` (rotation by 90°). -/
noncomputable def perp (e : E2) : E2 := !₂[-(e 1), e 0]

lemma perp_norm {e : E2} (he : ‖e‖ = 1) : ‖perp e‖ = 1 := by
  rw [EuclideanSpace.norm_eq] at *
  simp [perp, Fin.sum_univ_two] at *
  rw [add_comm]; exact he

lemma decomp {e : E2} (he : ‖e‖ = 1) (x : E2) : x = ⟪x, e⟫ • e + ⟪x, perp e⟫ • perp e := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq e
    rw [he] at this
    have h := congrArg (· ^ 2) this
    simp [Fin.sum_univ_two] at h
    rw [Real.sq_sqrt (by positivity)] at h
    linarith
  ext i
  fin_cases i <;> simp [perp, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
    dotProduct]
  · linear_combination (-(x.ofLp 0)) * h1
  · linear_combination (-(x.ofLp 1)) * h1

/-- `λ₀ = min{γ²/(32n), (γ⁴/(512n))²}`, equation (3). -/
noncomputable def lam0 (γ : ℝ) (n : ℕ) : ℝ := min (γ ^ 2 / (32 * n)) ((γ ^ 4 / (512 * n)) ^ 2)

/-- The hypotheses of Lemma 9, as stated in the paper, give `WedgeHyp` with `e₂ = perp e₁`. -/
theorem wedgeHyp_of_paper {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁)
    {η lam : ℝ} (hη : (n : ℝ) ≤ η) (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n)
    (hK1 : η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)))
    (hK2 : η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16)
    (hK3 : η * lam * Kstar γ n ≤ γ ^ 2 / 4) :
    WedgeHyp z γ e₁ (perp e₁) η lam (theta0 γ η n) := by
  have hγ := hd.gamma_pos
  have hγ1 := hd.gamma_le_one
  have hn : (0 : ℝ) < n := by exact_mod_cast hd.n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hd.n_pos
  have hη0 : 0 < η := by linarith
  set θ := theta0 γ η n with hθdef
  have hθ : θ = γ ^ 2 / 16 := by
    rw [hθdef, theta0, min_eq_left (by rw [le_div_iff₀ hn]; linarith), mul_one]
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  set ρ := η * lam with hρdef
  have hρ0 : 0 < ρ := mul_pos hη0 hlam
  -- λ is small
  have hl1 : lam ≤ γ ^ 4 / 512 := by
    have hx : γ ^ 4 / (512 * n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : γ ^ 4 ≤ 1 := by nlinarith
      nlinarith
    have hx0 : 0 ≤ γ ^ 4 / (512 * n) := by positivity
    calc lam ≤ (γ ^ 4 / (512 * n)) ^ 2 := hlam0.trans (min_le_right _ _)
      _ ≤ γ ^ 4 / (512 * n) := by nlinarith
      _ ≤ γ ^ 4 / 512 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hlam1 : lam ≤ 1 := by
    have : γ ^ 4 ≤ 1 := by nlinarith
    linarith
  -- 2c ≤ γ²θ/8, and ρ ≤ 1
  have h2c : 2 * (ρ * log (1 / lam)) ≤ γ ^ 2 * θ / 8 := by linarith
  have hlog32 : 1 ≤ log (2 * η / θ) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : (32 : ℝ) ≤ 2 * η / θ := by
      rw [hθ, le_div_iff₀ (by positivity)]
      nlinarith
    have := exp_one_lt_d9
    linarith
  have hρ1 : ρ ≤ 1 := by
    have : ρ * 1 ≤ ρ * log (2 * η / θ) := mul_le_mul_of_nonneg_left hlog32 hρ0.le
    have : γ ^ 2 * θ / 8 ≤ 1 := by rw [hθ]; nlinarith
    linarith
  refine ⟨hd, (perp_norm hd.e₁_norm).le,
    fun k => decomp hd.e₁_norm (z k), hη, hlam, hθ, ?_, ?_, hK3⟩
  · -- (d): ρ m̄ ≤ γ² θ₀ / 8
    have : log (η / θ) ≤ log (2 * η / θ) :=
      log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hθ0.le)
    have := mul_le_mul_of_nonneg_left this hρ0.le
    linarith
  · -- (c): 2η e^{-γA} ≤ γ² θ₀ / 4
    have hA : 8 * log (1 / lam) ≤ γ * (γ * θ / (2 * ρ)) := by
      rw [show γ * (γ * θ / (2 * ρ)) = γ ^ 2 * θ / (2 * ρ) by ring, le_div_iff₀ (by positivity)]
      linarith
    have he : exp (-(γ * (γ * θ / (2 * ρ)))) ≤ lam ^ 8 := by
      calc exp (-(γ * (γ * θ / (2 * ρ)))) ≤ exp (-(8 * log (1 / lam))) := exp_le_exp.2 (by linarith)
        _ = lam ^ 8 := by
          rw [one_div, log_inv, neg_mul_eq_mul_neg, neg_neg,
            show (8 : ℝ) * log lam = ((8 : ℕ) : ℝ) * log lam by norm_num, ← log_pow,
            exp_log (by positivity)]
    have h7 : lam ^ 7 ≤ lam := by
      calc lam ^ 7 = lam * lam ^ 6 := by ring
        _ ≤ lam * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hlam.le hlam1) hlam.le
        _ = lam := mul_one lam
    calc 2 * η * exp (-(γ * (γ * θ / (2 * ρ)))) ≤ 2 * η * lam ^ 8 :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = 2 * ρ * lam ^ 7 := by rw [hρdef]; ring
      _ ≤ 2 * 1 * lam := by
          apply mul_le_mul (by linarith) h7 (by positivity) (by norm_num)
      _ ≤ γ ^ 2 * θ / 4 := by rw [hθ]; nlinarith

/-- **Lemma 9 (Entry).** Let `d = 2`, `η ≥ n`, `0 < λ ≤ λ₀`, and assume (K1)–(K3), with
`c = ηλ ln(1/λ)`, `θ₀ = (γ²/16) min{1, η/n}` and `K_*` as in (3). Then every GD
trajectory reaches `P(w_t) ≤ θ₀` at some time `t`. -/
theorem lemma9 {z : Fin n → E2} {γ : ℝ} {e₁ : E2} (hd : Separable z γ e₁) {η lam : ℝ}
    (hη : (n : ℝ) ≤ η) (hlam : 0 < lam) (hlam0 : lam ≤ lam0 γ n)
    (hK1 : η * lam * log (2 * η / theta0 γ η n) ≤ 2 * (η * lam * log (1 / lam)))
    (hK2 : η * lam * log (1 / lam) ≤ γ ^ 2 * theta0 γ η n / 16)
    (hK3 : η * lam * Kstar γ n ≤ γ ^ 2 / 4)
    (w : ℕ → E2) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) :
    ∃ t, P z η (w t) ≤ theta0 γ η n :=
  (wedgeHyp_of_paper hd hη hlam hlam0 hK1 hK2 hK3).entry w hw

end LogReg
