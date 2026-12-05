/-
Section 7, Lemma 11, Step 9: counting the phases, and the induction on the number of samples.

* `count_phases`: if every phase from a time with `b ≥ a₀` lasts at most `ℓ` steps and
  either ends at `T` or multiplies `b` by `λ ≥ 1`, and `b ≤ B_max` before `T`, then from any
  `s` with `λⁿ b_s > B_max` at most `n ℓ` steps remain.
* `T_le_core`: for a process with data in `V` and rank `r ≥ 2`, given the bound `ℓ` for the
  projected processes, `T ≤ 64 ln B/(μ²c) + 1 + n₀ ℓ` with `n₀ = O(ln B)`.
* `lemma11_le`: Lemma 11 for all sample counts `m' ≤ m` at once, with constants that depend
  only on `(m, μ, c, Q, E)`. The induction is on `m`, with all parameters quantified inside,
  so the recursion to `(|S|, μ, c/2, 2Q, E+1)` uses the induction hypothesis directly.
* `lemma11`: Lemma 11 as stated in the paper.
-/
import LogReg.AuxSub

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

/-! ### Counting phases -/

/-- The counting argument of Step 9 (and of Lemma 12): phases of length at most `ℓ`, each of
which either ends at `T` or multiplies `b` by `λ`, with `b ≤ B_max` before `T`. -/
lemma count_phases {T : ℕ} {b : ℕ → ℝ} {a0 Bm lam ℓ : ℝ} (ha0 : 0 < a0) (hlam : 1 ≤ lam)
    (hℓ : 0 ≤ ℓ) (hbd : ∀ t < T, b t ≤ Bm)
    (hph : ∀ s < T, a0 ≤ b s → ∃ σ, s < σ ∧ σ ≤ T ∧ ((σ - s : ℕ) : ℝ) ≤ ℓ ∧
      (σ = T ∨ lam * b s ≤ b σ)) :
    ∀ n : ℕ, ∀ s < T, a0 ≤ b s → Bm < lam ^ n * b s → ((T - s : ℕ) : ℝ) ≤ n * ℓ := by
  intro n
  induction n with
  | zero =>
    intro s hs _ hB
    simp only [pow_zero, one_mul] at hB
    linarith [hbd s hs]
  | succ n ih =>
    intro s hs ha hB
    obtain ⟨σ, hsσ, hσT, hlen, hor⟩ := hph s hs ha
    have hn : ℓ ≤ ((n + 1 : ℕ) : ℝ) * ℓ := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hend : σ = T → ((T - s : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ℓ := by
      intro h; subst h; linarith
    rcases hor with h | h
    · exact hend h
    · rcases lt_or_eq_of_le hσT with hlt | heq
      · have hbs : 0 < b s := lt_of_lt_of_le ha0 ha
        have h1 : b s ≤ lam * b s := le_mul_of_one_le_left hbs.le hlam
        have hbσ : a0 ≤ b σ := ha.trans (h1.trans h)
        have hB' : Bm < lam ^ n * b σ := by
          have hpow : 0 ≤ lam ^ n := pow_nonneg (by linarith) n
          have := mul_le_mul_of_nonneg_left h hpow
          rw [pow_succ] at hB
          linarith [show lam ^ n * lam * b s = lam ^ n * (lam * b s) by ring]
        have h2 := ih σ hlt hbσ hB'
        have hcast : ((T - s : ℕ) : ℝ) = ((T - σ : ℕ) : ℝ) + ((σ - s : ℕ) : ℝ) := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [hcast]
        push_cast at h2 ⊢
        linarith
      · exact hend heq

/-! ### The bound for one process, rank at least two -/

/-- `K₁ = (1 + ln⁺ Q)/ln(1 + μ²/16) + 2`, the constant in `n₀ ≤ K₁ (1 + ln B)`. -/
noncomputable def K1 (μ Q : ℝ) : ℝ := (1 + max 0 (log Q)) / log (1 + μ ^ 2 / 16) + 2

/-- The number of phases: `n₀ = ⌈ln⁺(QB/(A_μ ln B))/ln(1 + μ²/16)⌉ + 1`. -/
noncomputable def n0 (μ Q B : ℝ) : ℕ :=
  ⌈max 0 (log (Q * B / (16 / μ * log B))) / log (1 + μ ^ 2 / 16)⌉₊ + 1

lemma K1_nonneg {μ : ℝ} (hμ : 0 < μ) (Q : ℝ) : 0 ≤ K1 μ Q := by
  have : 0 < log (1 + μ ^ 2 / 16) := log_pos (by have := sq_pos_of_pos hμ; linarith)
  have := le_max_left 0 (log Q)
  unfold K1; positivity

lemma n0_le {μ Q B : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hQ : 0 < Q) (hB : exp 1 ≤ B) :
    ((n0 μ Q B : ℕ) : ℝ) ≤ K1 μ Q * (1 + log B) := by
  have hB0 : 0 < B := lt_of_lt_of_le (exp_pos 1) hB
  have hlog : 1 ≤ log B := by rw [le_log_iff_exp_le hB0]; exact hB
  have hL : 0 < log (1 + μ ^ 2 / 16) := log_pos (by have := sq_pos_of_pos hμ; linarith)
  set X := max 0 (log (Q * B / (16 / μ * log B)))
  have hX0 : 0 ≤ X := le_max_left _ _
  have ha0 : 1 ≤ 16 / μ * log B := by
    have : 16 ≤ 16 / μ := by rw [le_div_iff₀ hμ]; nlinarith
    nlinarith
  have hX : X ≤ (1 + max 0 (log Q)) * (1 + log B) := by
    apply max_le
    · have := le_max_left 0 (log Q); positivity
    · have h1 : log (Q * B / (16 / μ * log B)) ≤ log (Q * B) :=
        log_le_log (by positivity) (div_le_self (by positivity) ha0)
      rw [log_mul hQ.ne' hB0.ne'] at h1
      have := le_max_right 0 (log Q)
      have := le_max_left 0 (log Q)
      nlinarith
  have hceil : (⌈X / log (1 + μ ^ 2 / 16)⌉₊ : ℝ) < X / log (1 + μ ^ 2 / 16) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hdiv : X / log (1 + μ ^ 2 / 16) ≤
      (1 + max 0 (log Q)) / log (1 + μ ^ 2 / 16) * (1 + log B) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hL]
    linarith
  unfold n0 K1
  push_cast
  nlinarith

namespace AuxProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {μ cl Q Eb : ℝ} (p : AuxProcess E m μ cl Q Eb)

/-- `λ^{n₀} A_μ ln B > QB`. -/
lemma pow_n0_gt : Q * p.B < (1 + μ ^ 2 / 16) ^ n0 μ Q p.B * (16 / μ * log p.B) := by
  have hμ := p.mu_pos
  have hB := p.B_pos
  have hQ := p.Q_pos
  have hlog := p.one_le_log_B
  have ha0 : 0 < 16 / μ * log p.B := by positivity
  have hL : 0 < log (1 + μ ^ 2 / 16) := log_pos (by have := sq_pos_of_pos hμ; linarith)
  set X := max 0 (log (Q * p.B / (16 / μ * log p.B)))
  have hn : X / log (1 + μ ^ 2 / 16) < n0 μ Q p.B := by
    unfold n0; push_cast
    linarith [Nat.le_ceil (X / log (1 + μ ^ 2 / 16))]
  have h1 : log (Q * p.B / (16 / μ * log p.B)) < n0 μ Q p.B * log (1 + μ ^ 2 / 16) := by
    rw [div_lt_iff₀ hL] at hn
    linarith [le_max_right 0 (log (Q * p.B / (16 / μ * log p.B)))]
  have h2 : Q * p.B / (16 / μ * log p.B) < (1 + μ ^ 2 / 16) ^ n0 μ Q p.B := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_pow]
    exact h1
  rwa [div_lt_iff₀ ha0] at h2

/-- Steps 4–9 for one process with data in `V`, given the bound `ℓ` on the projected
processes: `T ≤ 64 ln B/(μ²c) + 1 + n₀ ℓ`. -/
theorem T_le_core (hρT : p.ρ * p.T ≤ 1 / 2) (hb : p.Big) (hxV : ∀ t, p.x t ∈ p.V)
    (hvV : p.vstar ∈ p.V) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hρℓ : p.ρ * (ℓ + 1) ≤ μ ^ 2 / 64)
    (hsub : ∀ (m' : ℕ) (q : AuxProcess E m' μ (cl / 2) (2 * Q) (Eb + 1)), m' < m →
      q.B = p.B → q.ρ = p.ρ → q.ρ * q.T ≤ 1 / 2 → q.r + 1 ≤ p.r → (q.T : ℝ) ≤ ℓ) :
    (p.T : ℝ) ≤ 64 * log p.B / (μ ^ 2 * cl) + 1 + n0 μ Q p.B * ℓ := by
  have hμ := p.mu_pos
  have hcl := p.cl_pos
  have hlog := p.one_le_log_B
  set t0 := ⌈64 * log p.B / (μ ^ 2 * cl)⌉₊ with ht0
  have ht0le : (t0 : ℝ) ≤ 64 * log p.B / (μ ^ 2 * cl) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hnℓ : 0 ≤ (n0 μ Q p.B : ℝ) * ℓ := by positivity
  by_cases h : t0 < p.T
  · -- the first phase starts at `t₀`
    have hb0 : 16 / μ * log p.B ≤ p.b t0 := by
      have h1 := p.coord_lower hb.hE hρT p.norm_vstar.le p.margin t0 h.le
      have h2 : 64 * log p.B / (μ ^ 2 * cl) ≤ t0 := Nat.le_ceil _
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ μ * cl / 4)
      have e : μ * cl / 4 * (64 * log p.B / (μ ^ 2 * cl)) = 16 / μ * log p.B := by
        field_simp; ring
      unfold b; linarith
    have hcount := count_phases (T := p.T) (b := p.b) (a0 := 16 / μ * log p.B)
      (Bm := Q * p.B) (lam := 1 + μ ^ 2 / 16) (ℓ := ℓ) (by positivity)
      (by have := sq_nonneg μ; linarith) hℓ
      (fun t ht => (real_inner_le_norm _ _).trans
        (by rw [p.norm_vstar, mul_one]; exact p.x_le t ht))
      (fun s hs hbs => p.phase hρT hb hxV hvV hℓ hρℓ hsub hs hbs)
      (n0 μ Q p.B) t0 h hb0
      (lt_of_lt_of_le p.pow_n0_gt (mul_le_mul_of_nonneg_left hb0 (by positivity)))
    have hcast : (p.T : ℝ) = t0 + ((p.T - t0 : ℕ) : ℝ) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hcast]
    linarith
  · push Not at h
    have : (p.T : ℝ) ≤ t0 := by exact_mod_cast h
    linarith

/-! ### The induction -/

/-- The threshold `B₀` for `m` samples at the top level of the induction, given the threshold
`B₂` of the projected processes. -/
noncomputable def B0top (m : ℕ) (μ cl Q Eb B2 : ℝ) : ℝ :=
  1 + m + ((m : ℝ) + 2 + (Eb + 1) * Q) / cl + D μ cl Q Eb + 4 * D μ cl Q Eb / μ +
    2 * Eb / (μ * cl) + |B2|

lemma div_pow_le_div {B a : ℝ} (hB : 1 ≤ B) (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    a / B ^ k ≤ a / B := by
  apply div_le_div_of_nonneg_left ha (by linarith)
  calc B = B ^ 1 := (pow_one B).symm
    _ ≤ B ^ k := pow_le_pow_right₀ hB hk

lemma big_of_B0 {B2 : ℝ} (hB0 : B0top m μ cl Q Eb B2 ≤ p.B) : p.Big := by
  have hμ := p.mu_pos
  have hcl := p.cl_pos
  have hQ := p.Q_pos
  have hEb := p.Eb_nonneg
  have hB1 := p.one_le_B
  have hB := p.B_pos
  have hD := D_nonneg p
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have t1 : 0 ≤ ((m : ℝ) + 2 + (Eb + 1) * Q) / cl := by positivity
  have t2 : 0 ≤ 4 * D μ cl Q Eb / μ := by positivity
  have t3 : 0 ≤ 2 * Eb / (μ * cl) := by positivity
  have t4 := abs_nonneg B2
  unfold B0top at hB0
  -- each term of `B₀` is at most `B`
  have hBm : (m : ℝ) + 2 + (Eb + 1) * Q ≤ cl * p.B := by
    have : ((m : ℝ) + 2 + (Eb + 1) * Q) / cl ≤ p.B := by linarith
    rw [div_le_iff₀ hcl] at this; linarith
  have hBD : D μ cl Q Eb + 1 ≤ p.B := by linarith
  have hB4 : 4 * D μ cl Q Eb ≤ μ * p.B := by
    have : 4 * D μ cl Q Eb / μ ≤ p.B := by linarith
    rw [div_le_iff₀ hμ] at this; linarith
  have hB2 : 2 * Eb ≤ μ * cl * p.B := by
    have : 2 * Eb / (μ * cl) ≤ p.B := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hQ1 : (Eb + 1) * Q ≤ cl * p.B := by nlinarith
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `m/B¹¹ ≤ m/B < c`
    refine lt_of_le_of_lt (div_pow_le_div hB1 hm (by norm_num)) ?_
    rw [div_lt_iff₀ hB]; nlinarith
  · -- `1/B⁶ ≤ 1/B ≤ c/2`
    refine (div_pow_le_div hB1 zero_le_one (by norm_num)).trans ?_
    rw [div_le_div_iff₀ hB (by norm_num)]; nlinarith
  · -- `(E+1)Q ≤ cB ≤ cB⁵`
    have : p.B ≤ p.B ^ 5 := by
      calc p.B = p.B ^ 1 := (pow_one _).symm
        _ ≤ p.B ^ 5 := pow_le_pow_right₀ hB1 (by norm_num)
    nlinarith
  · -- `D/B⁵ ≤ D/B < 4`
    refine lt_of_le_of_lt (div_pow_le_div hB1 hD (by norm_num)) ?_
    rw [div_lt_iff₀ hB]; nlinarith
  · -- `4D/B⁵ ≤ 4D/B ≤ μ`
    refine (div_pow_le_div hB1 (by positivity) (by norm_num)).trans ?_
    rw [div_le_iff₀ hB]; linarith
  · -- `E/B⁶ ≤ E/B ≤ μc/2`
    refine (div_pow_le_div hB1 hEb (by norm_num)).trans ?_
    rw [div_le_iff₀ hB]; nlinarith

lemma B2_le_of_B0 {B2 : ℝ} (hB0 : B0top m μ cl Q Eb B2 ≤ p.B) : B2 ≤ p.B := by
  have hμ := p.mu_pos
  have hcl := p.cl_pos
  have hQ := p.Q_pos
  have hEb := p.Eb_nonneg
  have hD := D_nonneg p
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have t1 : 0 ≤ ((m : ℝ) + 2 + (Eb + 1) * Q) / cl := by positivity
  have t2 : 0 ≤ 4 * D μ cl Q Eb / μ := by positivity
  have t3 : 0 ≤ 2 * Eb / (μ * cl) := by positivity
  unfold B0top at hB0
  linarith [le_abs_self B2]

/-- Data with at least one sample have rank at least one. -/
lemma one_le_r (hm : 0 < m) : 1 ≤ p.r := by
  unfold r
  rw [Submodule.one_le_finrank_iff]
  intro h
  have hy := p.y_mem_V ⟨0, hm⟩
  rw [h, Submodule.mem_bot] at hy
  have := p.margin ⟨0, hm⟩
  rw [hy, inner_zero_right] at this
  linarith [p.mu_pos]

end AuxProcess

open AuxProcess

universe u

/-- **Lemma 11, for all sample counts up to `m`.** For all `μ, c, Q, E` there are `C ≥ 0`,
`B₀` and `ε_* > 0` such that, in every real inner product space, every process satisfying
(A1)–(A4) with `m' ≤ m` samples and `B ≥ B₀` has `T ≤ C (1 + ln B)^{r-1}`. The constants do
not depend on the space. -/
theorem lemma11_le (m : ℕ) : ∀ μ cl Q Eb : ℝ, ∃ C B0 εs : ℝ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ m' ≤ m, ∀ p : AuxProcess E m' μ cl Q Eb, B0 ≤ p.B → p.ρ * p.T ≤ 1 / 2 →
      p.ρ * (1 + log p.B) ^ (max 1 (p.r - 2)) ≤ εs →
      (p.T : ℝ) ≤ C * (1 + log p.B) ^ (p.r - 1) := by
  induction m with
  | zero =>
    intro μ cl Q Eb
    refine ⟨0, 0, 1, le_rfl, one_pos, fun E _ _ m' hm' p _ _ _ => ?_⟩
    have : m' = 0 := by omega
    subst this
    have hT : p.T = 0 := by
      by_contra h
      exact absurd (p.m_pos (by omega)) (lt_irrefl 0)
    rw [hT]; simp
  | succ m ih =>
    intro μ cl Q Eb
    by_cases hpar : 0 < μ ∧ 0 < cl ∧ 0 < Q ∧ 0 ≤ Eb
    swap
    · refine ⟨0, 0, 1, le_rfl, one_pos, fun E _ _ m' _ p _ _ _ => ?_⟩
      exact absurd ⟨p.mu_pos, p.cl_pos, p.Q_pos, p.Eb_nonneg⟩ hpar
    obtain ⟨hμ, hcl, hQ, hEb⟩ := hpar
    obtain ⟨C1, B1, ε1, hC1, hε1, h1⟩ := ih μ cl Q Eb
    obtain ⟨C2, B2, ε2, hC2, hε2, h2⟩ := ih μ (cl / 2) (2 * Q) (Eb + 1)
    -- constants for `m + 1` samples and rank `≥ 2`
    set ε3 := min ε2 (μ ^ 2 / 64 / (1 + C2)) with hε3
    set C3 := 64 / (μ ^ 2 * cl) + 1 + K1 μ Q * C2 with hC3
    have hε3pos : 0 < ε3 := lt_min hε2 (by positivity)
    have hC3pos : 0 ≤ C3 := by have := K1_nonneg hμ Q; positivity
    have hCr1 : 0 ≤ Crank1 μ cl := by
      unfold Crank1
      have := le_max_left 0 (log (2 * (16 / (3 * exp 1 * (μ ^ 2 / 2))) / cl))
      have : 0 ≤ 8 * max 0 (log (2 * (16 / (3 * exp 1 * (μ ^ 2 / 2))) / cl)) /
        (3 * (μ ^ 2 / 2) * cl) := by positivity
      linarith
    have hεr1 : 0 < epsRank1 (m + 1) μ cl := by
      unfold epsRank1; have := le_max_left 0 (log ((m + 1 : ℕ) / cl)); positivity
    refine ⟨C1 + Crank1 μ cl + C3,
      max B1 (max (B0rank1 μ cl Eb) (B0top (m + 1) μ cl Q Eb B2)),
      min ε1 (min (epsRank1 (m + 1) μ cl) ε3), by positivity,
      lt_min hε1 (lt_min hεr1 hε3pos), ?_⟩
    intro E _ _ m' hm' p hB hρT hε
    have hΛ1 : 1 ≤ 1 + log p.B := by linarith [p.one_le_log_B]
    have hΛpow : ∀ k : ℕ, 1 ≤ (1 + log p.B) ^ k := fun k => one_le_pow₀ hΛ1
    -- it suffices to bound `T` by one of the three constants
    have hmono : ∀ C' : ℝ, C' ≤ C1 + Crank1 μ cl + C3 →
        (p.T : ℝ) ≤ C' * (1 + log p.B) ^ (p.r - 1) →
        (p.T : ℝ) ≤ (C1 + Crank1 μ cl + C3) * (1 + log p.B) ^ (p.r - 1) := by
      intro C' hC' hT
      exact hT.trans (mul_le_mul_of_nonneg_right hC' (by linarith [hΛpow (p.r - 1)]))
    rcases Nat.lt_or_ge m' (m + 1) with hlt | hge
    · -- fewer samples: the induction hypothesis
      refine hmono C1 (by linarith) (h1 E m' (by omega) p ?_ hρT ?_)
      · exact (le_max_left _ _).trans hB
      · exact hε.trans (min_le_left _ _)
    have hm' : m' = m + 1 := by omega
    subst hm'
    rcases Nat.eq_zero_or_pos p.T with hT | hT
    · rw [hT]; push_cast; have := hΛpow (p.r - 1); positivity
    have hr1 := p.one_le_r (by omega)
    rcases Nat.lt_or_ge p.r 2 with hr | hr
    · -- rank one
      have hr' : p.r = 1 := by omega
      refine hmono (Crank1 μ cl) (by linarith) ?_
      rw [hr', Nat.sub_self, pow_zero, mul_one]
      refine p.rank_one hr' ((le_max_left _ _).trans ((le_max_right _ _).trans hB)) hρT ?_
      have := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
      rwa [hr', show max 1 (1 - 2) = 1 by norm_num, pow_one] at this
    -- rank at least two: Steps 1, 4–9
    refine hmono C3 (by linarith) ?_
    set Λ := 1 + log p.B with hΛ
    have hB3 : B0top (m + 1) μ cl Q Eb B2 ≤ p.B := (le_max_right _ _).trans
      ((le_max_right _ _).trans hB)
    have hεle3 : p.ρ * Λ ^ (max 1 (p.r - 2)) ≤ ε3 :=
      hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    -- Step 1: restrict to the span of the data
    set q := p.restrict (by omega : 0 < m + 1) with hq
    have hqB : q.B = p.B := rfl
    have hqT : q.T = p.T := rfl
    have hqρ : q.ρ = p.ρ := rfl
    have hqr : q.r = p.r := rfl
    -- `ℓ = C₂ Λ^{r-2}` and `ρ(ℓ + 1) ≤ δ_μ`
    set ℓ := C2 * Λ ^ (p.r - 2) with hℓ
    have hℓ0 : 0 ≤ ℓ := by have := hΛpow (p.r - 2); positivity
    have hρ0 := p.rho_nonneg
    have hpowle : Λ ^ (p.r - 2) ≤ Λ ^ (max 1 (p.r - 2)) :=
      pow_le_pow_right₀ hΛ1 (le_max_right _ _)
    have hρle : p.ρ ≤ p.ρ * Λ ^ (max 1 (p.r - 2)) :=
      le_mul_of_one_le_right hρ0 (hΛpow _)
    have hρℓ : q.ρ * (ℓ + 1) ≤ μ ^ 2 / 64 := by
      rw [hqρ]
      have h3 : p.ρ * Λ ^ (p.r - 2) ≤ ε3 :=
        (mul_le_mul_of_nonneg_left hpowle hρ0).trans hεle3
      have h4 : ε3 ≤ μ ^ 2 / 64 / (1 + C2) := min_le_right _ _
      have h5 : (1 + C2) * (μ ^ 2 / 64 / (1 + C2)) = μ ^ 2 / 64 := by
        field_simp
      have h6 : p.ρ * (ℓ + 1) = C2 * (p.ρ * Λ ^ (p.r - 2)) + p.ρ := by rw [hℓ]; ring
      have h7 := mul_le_mul_of_nonneg_left h3 hC2
      nlinarith
    -- the projected processes are covered by the induction hypothesis
    have hsub : ∀ (m'' : ℕ) (q' : AuxProcess E m'' μ (cl / 2) (2 * Q) (Eb + 1)), m'' < m + 1 →
        q'.B = q.B → q'.ρ = q.ρ → q'.ρ * q'.T ≤ 1 / 2 → q'.r + 1 ≤ q.r → (q'.T : ℝ) ≤ ℓ := by
      intro m'' q' hm'' hB' hρ' hT' hr'
      rw [hqB] at hB'
      rw [hqρ] at hρ'
      rw [hqr] at hr'
      have hε' : q'.ρ * (1 + log q'.B) ^ (max 1 (q'.r - 2)) ≤ ε2 := by
        rw [hB', hρ']
        refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 ?_) hρ0)
          (hεle3.trans (min_le_left _ _))
        omega
      have h := h2 E m'' (by omega) q' (by rw [hB']; exact B2_le_of_B0 p hB3) hT' hε'
      rw [hB'] at h
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 ?_) hC2)
      omega
    have hcore := q.T_le_core (by rw [hqρ, hqT]; exact hρT) (big_of_B0 q hB3)
      (restrict_x_mem p _) (restrict_vstar_mem p _) hℓ0 hρℓ hsub
    rw [hqT, hqB] at hcore
    -- `T ≤ 64 ln B/(μ²c) + 1 + n₀ ℓ ≤ C₃ Λ^{r-1}`
    have hn0 := n0_le hμ (p.mu_le_one (by omega)) hQ p.B_ge
    have hK1 := K1_nonneg hμ Q
    have hpow1 : Λ ≤ Λ ^ (p.r - 1) := le_self_pow₀ hΛ1 (by omega)
    have hpow2 : Λ * Λ ^ (p.r - 2) = Λ ^ (p.r - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hlogB := p.one_le_log_B
    have ha : 64 * log p.B / (μ ^ 2 * cl) + 1 ≤ (64 / (μ ^ 2 * cl) + 1) * Λ := by
      rw [hΛ]
      have : 0 ≤ 64 / (μ ^ 2 * cl) := by positivity
      have e : 64 * log p.B / (μ ^ 2 * cl) = 64 / (μ ^ 2 * cl) * log p.B := by ring
      nlinarith
    have hb' : (n0 μ Q p.B : ℝ) * ℓ ≤ K1 μ Q * C2 * Λ ^ (p.r - 1) := by
      calc (n0 μ Q p.B : ℝ) * ℓ ≤ K1 μ Q * Λ * ℓ := mul_le_mul_of_nonneg_right hn0 hℓ0
        _ = K1 μ Q * C2 * (Λ * Λ ^ (p.r - 2)) := by rw [hℓ]; ring
        _ = K1 μ Q * C2 * Λ ^ (p.r - 1) := by rw [hpow2]
    have hc : (64 / (μ ^ 2 * cl) + 1) * Λ ≤ (64 / (μ ^ 2 * cl) + 1) * Λ ^ (p.r - 1) :=
      mul_le_mul_of_nonneg_left hpow1 (by positivity)
    rw [hC3]
    nlinarith

/-- **Lemma 11 (auxiliary estimate with shrinkage).** There are constants `C`, `B₀` and
`ε_* > 0`, depending only on `(m, μ, c, Q, E)` (not on the space, the vectors `y_i` or `ρ`),
such that every process satisfying (A1)–(A3) and (A4), i.e. `ρT ≤ 1/2` and
`ρ(1 + ln B)^{max{1, r-2}} ≤ ε_*`, with `B ≥ B₀`, has `T ≤ C (1 + ln B)^{r-1}`, where
`r = dim span{y_i}`. -/
theorem lemma11 (m : ℕ) (μ cl Q Eb : ℝ) :
    ∃ C B0 εs : ℝ, 0 < εs ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (p : AuxProcess E m μ cl Q Eb), B0 ≤ p.B → p.ρ * p.T ≤ 1 / 2 →
      p.ρ * (1 + log p.B) ^ (max 1 (finrank ℝ (Submodule.span ℝ (Set.range p.y)) - 2)) ≤ εs →
      (p.T : ℝ) ≤ C * (1 + log p.B) ^ (finrank ℝ (Submodule.span ℝ (Set.range p.y)) - 1) := by
  obtain ⟨C, B0, εs, -, hε, h⟩ := lemma11_le.{u} m μ cl Q Eb
  exact ⟨C, B0, εs, hε, fun E _ _ p hB hρT hε' => h E m le_rfl p hB hρT hε'⟩

end LogReg
