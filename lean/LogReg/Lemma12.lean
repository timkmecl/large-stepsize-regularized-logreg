/-
Section 7, Lemma 12 (counting blocks), Steps 4–6, and Lemma 12.

* Step 4 (`a_return`): a returning block multiplies `a` by `1 + γ²/3` (via `M ≥ (2/5) γ a_s`;
  the paper has `0.41`).
* Step 5 (`a_large`): a large step multiplies `a` by `1 - ρ + γ²/(68n)`.
* Step 6: every *unit* (a returning block; a non-returning block ending at a large step,
  with that step; a lone large step; a block ending at `T`) starting in `[t_a, t_b)` lasts at
  most `ℓ + 1` steps and either reaches `t_b` or multiplies `a` by `1 + γ²/(140n)`
  (`unit`). Counting units (`count_units`) gives `t_b - t_a ≤ N (ℓ + 1)`.
* `lemma12`: Lemma 12 as stated in the paper, with `C_b`, `B₀`, `ε_*` from Lemma 11 at the
  parameters `(m, γ/2, γ²/32, 17n/γ, 1)`, `m ≤ n - 1`.
-/
import LogReg.Blocks

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

/-- Counting units: each unit starting at `s ∈ [t_a, t_b)` lasts at most `ℓ` steps and
either reaches `t_b` or multiplies `b` by `λ`; `b ≤ B_max` on `[t_a, t_b)`. -/
lemma count_units {ta tb : ℕ} {b : ℕ → ℝ} {Bm lam ℓ : ℝ} (hlam : 1 ≤ lam) (hℓ : 0 ≤ ℓ)
    (hpos : ∀ t, ta ≤ t → t < tb → 0 < b t) (hbd : ∀ t, ta ≤ t → t < tb → b t ≤ Bm)
    (hph : ∀ s, ta ≤ s → s < tb → ∃ σ, s < σ ∧ ((σ - s : ℕ) : ℝ) ≤ ℓ ∧
      (tb ≤ σ ∨ lam * b s ≤ b σ)) :
    ∀ k : ℕ, ∀ s, ta ≤ s → s < tb → Bm < lam ^ k * b s → ((tb - s : ℕ) : ℝ) ≤ k * ℓ := by
  intro k
  induction k with
  | zero =>
    intro s hsa hsb hB
    simp only [pow_zero, one_mul] at hB
    linarith [hbd s hsa hsb]
  | succ k ih =>
    intro s hsa hsb hB
    obtain ⟨σ, hsσ, hlen, hor⟩ := hph s hsa hsb
    have hk : ℓ ≤ ((k + 1 : ℕ) : ℝ) * ℓ := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    rcases hor with h | h
    · have : ((tb - s : ℕ) : ℝ) ≤ ((σ - s : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    · by_cases hσ : tb ≤ σ
      · have : ((tb - s : ℕ) : ℝ) ≤ ((σ - s : ℕ) : ℝ) := by exact_mod_cast (by omega)
        linarith
      push Not at hσ
      have hbs := hpos s hsa hsb
      have hB' : Bm < lam ^ k * b σ := by
        have hpow : 0 ≤ lam ^ k := pow_nonneg (by linarith) k
        have := mul_le_mul_of_nonneg_left h hpow
        rw [pow_succ] at hB
        linarith [show lam ^ k * lam * b s = lam ^ k * (lam * b s) by ring]
      have h2 := ih σ (by omega) hσ hB'
      have hcast : ((tb - s : ℕ) : ℝ) = ((tb - σ : ℕ) : ℝ) + ((σ - s : ℕ) : ℝ) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [hcast]
      push_cast at h2 ⊢
      linarith

namespace Traj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (g : Traj E n)

section steps

variable {T ta tb : ℕ} {A : ℝ} (h : g.L12 T ta tb A)
include h

lemma L12.rho_le' : g.ρ ≤ g.γ ^ 2 / 272 := by
  have hγ := g.gamma_pos
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast g.n_pos
  refine h.rho_le.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith))

/-- `a_t ≤ 17η/γ` on `[t_a, T]`. -/
lemma a_le_cap {t : ℕ} (h1 : ta ≤ t) (h2 : t ≤ T) : g.a t ≤ 17 * g.η / g.γ :=
  (g.a_le_norm t).trans (h.P1 t h1 h2)

/-- Step 5: a large step at `t ∈ [t_a, T)` multiplies `a` by `1 - ρ + γ²/(68n)`. -/
lemma a_large {t : ℕ} (h1 : ta ≤ t) (h2 : t < T) (hL : g.Large t) :
    (1 - g.ρ + g.γ ^ 2 / (68 * n)) * g.a t ≤ g.a (t + 1) := by
  obtain ⟨i, hi⟩ := hL
  have hγ := g.gamma_pos
  have hn := g.n_pos'
  have hst := g.a_step t
  have hP : g.B / 4 ≤ g.Pt t := hi.trans (g.om_le_Pt i t)
  have hcap := g.a_le_cap h h1 h2.le
  -- `γ P_t ≥ γ B/4 = γ η/(4n) ≥ γ² a_t/(68n)`
  have h3 : g.γ ^ 2 / (68 * n) * g.a t ≤ g.γ * (g.B / 4) := by
    have e : g.γ * (g.B / 4) = g.γ ^ 2 / (68 * n) * (17 * g.η / g.γ) := by
      rw [g.eta_eq]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hcap (by positivity)
  have h4 : g.γ * (g.B / 4) ≤ g.γ * g.Pt t := mul_le_mul_of_nonneg_left hP hγ.le
  nlinarith

variable {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hρℓ : g.ρ * ℓ ≤ g.γ ^ 2 / (272 * n))

include hρℓ in
/-- Step 4: a returning block multiplies `a` by `1 + γ²/3`. -/
theorem a_return {s σ : ℕ} (hsa : ta ≤ s) (hsb : s < tb) (hnl : ∀ i, g.om i s < g.B / 4)
    (hsσ : s < σ) (hlen : ((σ - s : ℕ) : ℝ) ≤ ℓ)
    {i : Fin n} (hi : i ∈ g.Gc s) (hret : g.m i σ ≤ 8 * log g.B) :
    (1 + g.γ ^ 2 / 3) * g.a s ≤ g.a σ := by
  have hγ := g.gamma_pos
  have hγ1 := g.gamma_le_one
  have hρ1 := h.rho_le_one
  have hρ0 := g.rho_nonneg
  have ha := g.a_s_pos h hsa hsb
  set k := σ - s with hk
  have hσ : σ = s + k := by omega
  set M := ∑ j ∈ Finset.range k, g.Pt (s + j) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => g.Pt_nonneg _
  -- `kρ ≤ γ²/(272n) ≤ γ²/64`
  have hkρ : (k : ℝ) * g.ρ ≤ g.γ ^ 2 / 64 := by
    have h1 := mul_le_mul_of_nonneg_left hlen hρ0
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast g.n_pos
    have h2 : g.γ ^ 2 / (272 * n) ≤ g.γ ^ 2 / 64 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    nlinarith
  -- telescoping: `m_s - m_σ ≤ kρ (‖w_s‖ + M) + M`
  have htel := g.m_telescope i s k
  have hnorm : ∀ j ∈ Finset.range k, g.ρ * ‖g.w (s + j)‖ ≤ g.ρ * (‖g.w s‖ + M) := by
    intro j hj
    rw [Finset.mem_range] at hj
    apply mul_le_mul_of_nonneg_left _ hρ0
    refine (g.norm_telescope hρ1 s j).trans (add_le_add (le_refl _) ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
      (fun _ _ _ => g.Pt_nonneg _)
  have h1 : g.m i s - g.m i (s + k) ≤ k * g.ρ * (‖g.w s‖ + M) + M := by
    refine htel.trans ?_
    rw [Finset.sum_add_distrib]
    have := Finset.sum_le_sum hnorm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  rw [← hσ] at h1
  -- `m_s ≥ γ a_s/2` and `m_σ ≤ 8 ln B ≤ γ a_s/16`
  have h2 := g.m_Gc_ge h hsa hsb hnl hi
  have h3 : 8 * log g.B ≤ g.γ * g.a s / 16 := by
    have := h.gA_ge
    have := mul_le_mul_of_nonneg_left (h.P2 s hsa hsb) hγ.le
    linarith
  -- `‖w_s‖ ≤ 9 a_s/(8γ)`
  have h4 := g.norm_w_le hρ1 (h.P3 s hsa hsb) ha.le
  -- so `M ≥ (2/5) γ a_s`
  have h5 : (k : ℝ) * g.ρ * ‖g.w s‖ ≤ g.γ ^ 2 / 64 * (9 * g.a s / (8 * g.γ)) :=
    mul_le_mul hkρ h4 (norm_nonneg _) (by positivity)
  have e5 : g.γ ^ 2 / 64 * (9 * g.a s / (8 * g.γ)) = 9 * g.γ * g.a s / 512 := by
    field_simp; ring
  have h6 : (k : ℝ) * g.ρ * M ≤ M / 64 := by
    have : g.γ ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right hkρ hM0
    nlinarith
  have hMge : 2 / 5 * (g.γ * g.a s) ≤ M := by nlinarith
  -- `a_σ ≥ (1-ρ)^k (a_s + γ M) ≥ (1 - γ²/64)(1 + 2γ²/5) a_s`
  have hit := g.a_iter hρ1 s k
  rw [← hσ] at hit
  have hpow : 1 - g.γ ^ 2 / 64 ≤ (1 - g.ρ) ^ k := by
    have := g.one_sub_le_pow hρ1 k; linarith
  have h7 : (1 + 2 * g.γ ^ 2 / 5) * g.a s ≤ g.a s + g.γ * M := by nlinarith
  have hx : 0 ≤ 1 - g.γ ^ 2 / 64 := by nlinarith
  have h8 : (1 - g.γ ^ 2 / 64) * ((1 + 2 * g.γ ^ 2 / 5) * g.a s) ≤
      (1 - g.ρ) ^ k * (g.a s + g.γ * M) :=
    mul_le_mul hpow h7 (by positivity) (by linarith)
  have h9 : (1 + g.γ ^ 2 / 3) * g.a s ≤ (1 - g.γ ^ 2 / 64) * ((1 + 2 * g.γ ^ 2 / 5) * g.a s) := by
    have hy : 0 ≤ g.γ ^ 2 := sq_nonneg _
    have hy1 : g.γ ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ (49 * g.γ ^ 2 / 960 - g.γ ^ 4 / 160) * g.a s := by
      apply mul_nonneg _ ha.le; nlinarith
    nlinarith
  linarith

include hℓ hρℓ in
/-- Step 6: every unit starting in `[t_a, t_b)` lasts at most `ℓ + 1` steps and either
reaches `t_b` or multiplies `a` by `1 + γ²/(140n)`. -/
theorem unit
    (hsub : ∀ (m' : ℕ) (q : AuxProcess E m' (g.γ / 2) (g.γ ^ 2 / 32) (17 * n / g.γ) 1),
      m' < n → q.B = g.B → q.ρ = g.ρ → q.ρ * q.T ≤ 1 / 2 → q.r + 1 ≤ g.r → (q.T : ℝ) ≤ ℓ)
    {s : ℕ} (hsa : ta ≤ s) (hsb : s < tb) :
    ∃ σ, s < σ ∧ ((σ - s : ℕ) : ℝ) ≤ ℓ + 1 ∧
      (tb ≤ σ ∨ (1 + g.γ ^ 2 / (140 * n)) * g.a s ≤ g.a σ) := by
  have hγ := g.gamma_pos
  have hγ1 := g.gamma_le_one
  have hn := g.n_pos'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast g.n_pos
  have hρ1 := h.rho_le_one
  have hρ0 := g.rho_nonneg
  have hρ := h.rho_le
  have ha := g.a_s_pos h hsa hsb
  have hsT : s < T := lt_of_lt_of_le hsb h.tb_le
  have hy : g.γ ^ 2 / n ≤ 1 := by
    rw [div_le_one hn]; nlinarith
  -- `1 - ρ + γ²/(68n) ≥ 1 + 3γ²/(272n)`
  have hfac : 1 + 3 * g.γ ^ 2 / (272 * n) ≤ 1 - g.ρ + g.γ ^ 2 / (68 * n) := by
    have e : g.γ ^ 2 / (68 * n) = 4 * (g.γ ^ 2 / (272 * n)) := by field_simp; ring
    have e2 : 3 * g.γ ^ 2 / (272 * n) = 3 * (g.γ ^ 2 / (272 * n)) := by ring
    linarith
  have hlam3 : g.γ ^ 2 / (140 * n) ≤ 3 * g.γ ^ 2 / (272 * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases hL : g.Large s
  · -- a lone large step
    refine ⟨s + 1, by omega, ?_, Or.inr ?_⟩
    · rw [show s + 1 - s = 1 by omega]; push_cast; linarith
    · have := g.a_large h hsa hsT hL
      have : (1 + g.γ ^ 2 / (140 * n)) * g.a s ≤ (1 - g.ρ + g.γ ^ 2 / (68 * n)) * g.a s :=
        mul_le_mul_of_nonneg_right (by linarith) ha.le
      linarith
  have hnl : ∀ i, g.om i s < g.B / 4 := by
    intro i; by_contra hc; push Not at hc; exact hL ⟨i, hc⟩
  obtain ⟨σ, hsσ, hσT, hlen, hok, hend⟩ := g.block_end h hℓ hρℓ hsub hsa hsb hnl
  have hkρ : ((σ - s : ℕ) : ℝ) * g.ρ ≤ g.γ ^ 2 / (272 * n) := by
    have := mul_le_mul_of_nonneg_left hlen hρ0; linarith
  rcases hend with hT | ⟨hσT', hret | hlarge⟩
  · -- the block ends at `T ≥ t_b`
    have := h.tb_le
    exact ⟨σ, hsσ, by linarith, Or.inl (by omega)⟩
  · -- a returning block
    obtain ⟨i, hi, hm⟩ := hret
    refine ⟨σ, hsσ, by linarith, Or.inr ?_⟩
    have := g.a_return h hρℓ hsa hsb hnl hsσ hlen hi hm
    have : (1 + g.γ ^ 2 / (140 * n)) * g.a s ≤ (1 + g.γ ^ 2 / 3) * g.a s := by
      apply mul_le_mul_of_nonneg_right _ ha.le
      have : g.γ ^ 2 / (140 * n) ≤ g.γ ^ 2 / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
      linarith
    linarith
  · -- a non-returning block ending at a large step, with that step
    refine ⟨σ + 1, by omega, ?_, Or.inr ?_⟩
    · rw [show σ + 1 - s = (σ - s) + 1 by omega]; push_cast; linarith
    · -- `a_σ ≥ (1-ρ)^k a_s ≥ (1 - γ²/(272n)) a_s`
      have hit := g.a_iter hρ1 s (σ - s)
      rw [show s + (σ - s) = σ by omega] at hit
      have hsum : 0 ≤ g.γ * ∑ j ∈ Finset.range (σ - s), g.Pt (s + j) :=
        mul_nonneg hγ.le (Finset.sum_nonneg fun j _ => g.Pt_nonneg _)
      have hpow : 1 - g.γ ^ 2 / (272 * n) ≤ (1 - g.ρ) ^ (σ - s) := by
        have := g.one_sub_le_pow hρ1 (σ - s); linarith
      have hp0 : 0 ≤ (1 - g.ρ) ^ (σ - s) := pow_nonneg (g.one_sub_rho_nonneg hρ1) _
      have h1 : (1 - g.γ ^ 2 / (272 * n)) * g.a s ≤ g.a σ := by
        have := mul_le_mul_of_nonneg_right hpow ha.le
        have := mul_le_mul_of_nonneg_left hsum hp0
        nlinarith
      have hx : 0 ≤ 1 - g.γ ^ 2 / (272 * n) := by
        have : g.γ ^ 2 / (272 * n) ≤ 1 / 272 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have h2 := g.a_large h (by omega) hσT' hlarge
      have hfac0 : 0 ≤ 1 - g.ρ + g.γ ^ 2 / (68 * n) := by
        have : 0 ≤ 3 * g.γ ^ 2 / (272 * n) := by positivity
        linarith
      have h3 : (1 - g.ρ + g.γ ^ 2 / (68 * n)) * ((1 - g.γ ^ 2 / (272 * n)) * g.a s) ≤
          (1 - g.ρ + g.γ ^ 2 / (68 * n)) * g.a σ := mul_le_mul_of_nonneg_left h1 hfac0
      have h4 : (1 + 3 * g.γ ^ 2 / (272 * n)) * ((1 - g.γ ^ 2 / (272 * n)) * g.a s) ≤
          (1 - g.ρ + g.γ ^ 2 / (68 * n)) * ((1 - g.γ ^ 2 / (272 * n)) * g.a s) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      -- `(1 + 3y/272)(1 - y/272) ≥ 1 + y/140` for `y = γ²/n ≤ 1`
      have h5 : (1 + g.γ ^ 2 / (140 * n)) * g.a s ≤
          (1 + 3 * g.γ ^ 2 / (272 * n)) * ((1 - g.γ ^ 2 / (272 * n)) * g.a s) := by
        set y := g.γ ^ 2 / n with hydef
        have hy0 : 0 ≤ y := by positivity
        have e1 : g.γ ^ 2 / (140 * n) = y / 140 := by rw [hydef]; field_simp
        have e2 : 3 * g.γ ^ 2 / (272 * n) = 3 * y / 272 := by rw [hydef]; field_simp
        have e3 : g.γ ^ 2 / (272 * n) = y / 272 := by rw [hydef]; field_simp
        rw [e1, e2, e3]
        have : 0 ≤ (y / 136 - y / 140 - 3 * y ^ 2 / 73984) * g.a s := by
          apply mul_nonneg _ ha.le; nlinarith
        nlinarith
      linarith

include hℓ hρℓ in
/-- **Lemma 12, with an abstract block length `ℓ`.** -/
theorem blocks_core
    (hsub : ∀ (m' : ℕ) (q : AuxProcess E m' (g.γ / 2) (g.γ ^ 2 / 32) (17 * n / g.γ) 1),
      m' < n → q.B = g.B → q.ρ = g.ρ → q.ρ * q.T ≤ 1 / 2 → q.r + 1 ≤ g.r → (q.T : ℝ) ≤ ℓ) :
    ((tb - ta : ℕ) : ℝ) ≤ (1 + 280 * n / g.γ ^ 2 * log (17 * g.η / (g.γ * A))) * (ℓ + 1) := by
  have hγ := g.gamma_pos
  have hγ1 := g.gamma_le_one
  have hn := g.n_pos'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast g.n_pos
  have hA := h.A_pos
  set lam := 1 + g.γ ^ 2 / (140 * n) with hlam
  set Bm := 17 * g.η / g.γ with hBm
  have hx1 : g.γ ^ 2 / (140 * n) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hL : g.γ ^ 2 / (280 * n) ≤ log lam := by
    have := half_le_log_one_add (by positivity) hx1
    have e : g.γ ^ 2 / (140 * n) / 2 = g.γ ^ 2 / (280 * n) := by field_simp; ring
    linarith
  have hLpos : 0 < log lam := lt_of_lt_of_le (by positivity) hL
  have hlam1 : 1 ≤ lam := by
    have : 0 ≤ g.γ ^ 2 / (140 * n) := by positivity
    linarith
  -- `A ≤ a_{t_a} ≤ B_max`, so `ln(B_max/A) ≥ 0`
  have hAa := h.P2 ta le_rfl h.ta_lt
  have hcap := g.a_le_cap h le_rfl (h.ta_lt.le.trans h.tb_le)
  have hAB : A ≤ Bm := hAa.trans hcap
  have hX0 : 0 ≤ log (Bm / A) := log_nonneg (by rw [le_div_iff₀ hA]; linarith)
  -- the number of units `k₀ = ⌊ln(B_max/A)/ln λ⌋ + 1`
  set k0 := ⌊log (Bm / A) / log lam⌋₊ + 1 with hk0
  have hk0gt : log (Bm / A) / log lam < k0 := by
    rw [hk0]; push_cast; exact Nat.lt_floor_add_one _
  have hk0le : (k0 : ℝ) ≤ 1 + 280 * n / g.γ ^ 2 * log (17 * g.η / (g.γ * A)) := by
    have h1 : (⌊log (Bm / A) / log lam⌋₊ : ℝ) ≤ log (Bm / A) / log lam :=
      Nat.floor_le (div_nonneg hX0 hLpos.le)
    have h2 : log (Bm / A) / log lam ≤ log (Bm / A) / (g.γ ^ 2 / (280 * n)) :=
      div_le_div_of_nonneg_left hX0 (by positivity) hL
    have e : log (Bm / A) / (g.γ ^ 2 / (280 * n)) = 280 * n / g.γ ^ 2 * log (17 * g.η / (g.γ * A)) := by
      rw [hBm, div_div]; field_simp
    rw [hk0]; push_cast; linarith
  have hpow : Bm < lam ^ k0 * g.a ta := by
    have h1 : log (Bm / A) < k0 * log lam := by rwa [div_lt_iff₀ hLpos] at hk0gt
    have h2 : Bm / A < lam ^ k0 := by
      have hBm0 : 0 < Bm := lt_of_lt_of_le hA hAB
      rw [← log_lt_log_iff (div_pos hBm0 hA) (pow_pos (by linarith) k0), log_pow]; exact h1
    rw [div_lt_iff₀ hA] at h2
    have := mul_le_mul_of_nonneg_left hAa (pow_nonneg (by linarith) k0 : (0 : ℝ) ≤ lam ^ k0)
    linarith
  have hcount := count_units (ta := ta) (tb := tb) (b := g.a) (Bm := Bm) (lam := lam)
    (ℓ := ℓ + 1) hlam1 (by linarith)
    (fun t h1 h2 => g.a_s_pos h h1 h2)
    (fun t h1 h2 => g.a_le_cap h h1 (h2.le.trans h.tb_le))
    (fun s h1 h2 => g.unit h hℓ hρℓ hsub h1 h2)
    k0 ta le_rfl h.ta_lt hpow
  refine hcount.trans (mul_le_mul_of_nonneg_right hk0le (by linarith))

end steps

end Traj

universe u

/-- **Lemma 12 (counting blocks).** For `n` samples and margin `γ` there are constants
`C_b ≥ 0`, `B₀` and `ε_* > 0` (from Lemma 11 with parameters `(m, γ/2, γ²/32, 17n/γ, 1)`,
`m ≤ n - 1`) such that the following holds in every real inner product space. Let the data
have rank `r ≥ 2`, `ℓ_* = C_b (1 + ln B)^{r-2}` and `ε = ρ ℓ_*`, and suppose `B ≥ B₀`,
`ε ≤ γ²/(272n)` and `ρ(1 + ln B)^{max{1, r-3}} ≤ ε_*`, together with the remaining
hypotheses of the paper (`B ≥ max{n, e}`, `B⁻⁶ ≤ γ²/32`, `ρ ≤ γ²/(272n)`, `A ≥ 128 ln B/γ`,
`w₀ ∈ V`, and (P1)–(P3) on `t_a < t_b ≤ T`, where `P_t > θ₀ = γ²/16` for `t < T`). Then
`t_b - t_a ≤ N (ℓ_* + 1)` with `N = 1 + (280n/γ²) ln(17η/(γA))`. -/
theorem lemma12 (n : ℕ) (γ : ℝ) : ∃ Cb B0 εs : ℝ, 0 ≤ Cb ∧ 0 < εs ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Traj E n),
      g.γ = γ → 2 ≤ g.r → B0 ≤ g.B →
      g.ρ * (1 + log g.B) ^ (max 1 (g.r - 3)) ≤ εs →
      g.ρ * (Cb * (1 + log g.B) ^ (g.r - 2)) ≤ γ ^ 2 / (272 * n) →
      ∀ (T ta tb : ℕ) (A : ℝ), g.L12 T ta tb A →
      ((tb - ta : ℕ) : ℝ) ≤ (1 + 280 * n / γ ^ 2 * log (17 * g.η / (γ * A))) *
        (Cb * (1 + log g.B) ^ (g.r - 2) + 1) := by
  obtain ⟨C, B0, εs, hC, hε, H⟩ := lemma11_le.{u} (n - 1) (γ / 2) (γ ^ 2 / 32) (17 * n / γ) 1
  refine ⟨C, B0, εs, hC, hε, fun E _ _ g hγ hr hB hεs hρℓ T ta tb A h => ?_⟩
  subst hγ
  have hΛ1 : 1 ≤ 1 + log g.B := by
    have := h.one_le_log_B; linarith
  have hρ0 := g.rho_nonneg
  refine g.blocks_core h (by have := one_le_pow₀ (n := g.r - 2) hΛ1; positivity) hρℓ ?_
  intro m' q hm' hqB hqρ hqT hqr
  have hε' : q.ρ * (1 + log q.B) ^ (max 1 (q.r - 2)) ≤ εs := by
    rw [hqB, hqρ]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 ?_) hρ0) hεs
    omega
  have h1 := H E m' (by omega) q (by rw [hqB]; exact hB) hqT hε'
  rw [hqB] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 ?_) hC)
  omega

end LogReg
