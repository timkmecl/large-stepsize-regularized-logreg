/-
Section 7, Lemma 12 (counting blocks), Steps 2 and 3.

The hypotheses of Lemma 12 are collected in `L12`. The paper's entry time `τ` is replaced by
any horizon `T` with `P_t > θ₀ = γ²/16` for `t < T` and (P1) on `[t_a, T]`; this is all the
proof uses, and it keeps every block finite.

Fix `s ∈ [t_a, t_b)` that is not a large step. With `R = ‖w_s‖`, `u = w_s/R`,
`P = I - uuᵀ`, `α_i = ⟪u, z_i⟫` and `𝒢 = {i : ⟪P e₁, P z_i⟫ ≥ γ/2}`:

* Step 2: `α_i > 0` for all `i`, `α_i > γ/2` and `m_{i,s} ≥ γa_s/2 ≥ 64 ln B` for `i ∉ 𝒢`,
  and `𝒢` is proper (`G_ne_univ`).
* Step 3: on a window `[s, t₁]` without large steps and with the outside margins above
  `8 ln B`, the samples in `𝒢` form an auxiliary process (`block`) with parameters
  `(|𝒢|, γ/2, γ²/32, 17n/γ, 1)`, of rank at most `r - 1` (`block_r`).
* `block_end`: with a bound `ℓ` for such processes and `ρℓ ≤ γ²/(272n)`, the block started
  at `s` ends at some `σ ≤ s + ℓ`: at `T`, at a large step, or when an outside margin falls
  to `8 ln B` (a return).
-/
import LogReg.Traj

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

/-- `M ≥ k ln B` gives `ω(M) ≤ B/B^k`. -/
lemma omg_le_of_ge {B M : ℝ} (hB : 0 < B) (k : ℕ) (h : k * log B ≤ M) :
    omg B M ≤ B / B ^ k := by
  unfold omg
  have h1 := sig_le_exp_neg M
  have h2 : exp (-M) ≤ exp (-(k * log B)) := exp_le_exp.2 (by linarith)
  have h3 : exp (-(k * log B)) = 1 / B ^ k := by
    rw [exp_neg, ← log_pow, exp_log (pow_pos hB k), one_div]
  rw [h3] at h2
  calc B * sig M ≤ B * (1 / B ^ k) := mul_le_mul_of_nonneg_left (h1.trans h2) hB.le
    _ = B / B ^ k := by ring

namespace Traj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (g : Traj E n)

/-- The hypotheses of Lemma 12, with the horizon `T` in place of `τ`. -/
structure L12 (g : Traj E n) (T ta tb : ℕ) (A : ℝ) : Prop where
  B_ge_n : (n : ℝ) ≤ g.B
  B_ge_e : exp 1 ≤ g.B
  B6 : 1 / g.B ^ 6 ≤ g.γ ^ 2 / 32
  rho_le : g.ρ ≤ g.γ ^ 2 / (272 * n)
  A_ge : 128 * log g.B / g.γ ≤ A
  outside : ∀ t < T, g.γ ^ 2 / 16 < g.Pt t
  ta_lt : ta < tb
  tb_le : tb ≤ T
  P1 : ∀ t, ta ≤ t → t ≤ T → ‖g.w t‖ ≤ 17 * g.η / g.γ
  P2 : ∀ t, ta ≤ t → t < tb → A ≤ g.a t
  P3 : ∀ t, ta ≤ t → t < tb → ‖g.Et t‖ ≤ g.γ * g.a t / 16
  w0_mem : g.w 0 ∈ g.V

instance : FiniteDimensional ℝ g.V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- `t` is a large step: some `ω_{i,t} ≥ B/4`. -/
def Large (t : ℕ) : Prop := ∃ i, g.B / 4 ≤ g.om i t

/-! ### The block quantities -/

/-- `R = ‖w_s‖`. -/
noncomputable def R (s : ℕ) : ℝ := ‖g.w s‖

/-- `u = w_s/R`. -/
noncomputable def u (s : ℕ) : E := (g.R s)⁻¹ • g.w s

/-- `P e₁`. -/
noncomputable def Pe (s : ℕ) : E := projU (g.u s) g.e₁

/-- `α_i = ⟪u, z_i⟫`. -/
noncomputable def al (s : ℕ) (i : Fin n) : ℝ := ⟪g.u s, g.z i⟫

/-- `𝒢 = {i : ⟪P e₁, P z_i⟫ ≥ γ/2}`. -/
noncomputable def G (s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => g.γ / 2 ≤ ⟪g.Pe s, projU (g.u s) (g.z i)⟫

/-- The complement of `𝒢`. -/
noncomputable def Gc (s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ¬ g.γ / 2 ≤ ⟪g.Pe s, projU (g.u s) (g.z i)⟫

/-- `p_t = ⟪w_t, u⟫`. -/
noncomputable def pc (s t : ℕ) : ℝ := ⟪g.w t, g.u s⟫

/-- Inside a block: no large step, and the outside margins are above `8 ln B`. -/
def Ok (s t : ℕ) : Prop := (∀ i, g.om i t < g.B / 4) ∧ ∀ i ∈ g.Gc s, 8 * log g.B < g.m i t

lemma mem_G {s : ℕ} {i : Fin n} : i ∈ g.G s ↔ g.γ / 2 ≤ ⟪g.Pe s, projU (g.u s) (g.z i)⟫ := by
  simp [G]

lemma mem_Gc {s : ℕ} {i : Fin n} : i ∈ g.Gc s ↔ ⟪g.Pe s, projU (g.u s) (g.z i)⟫ < g.γ / 2 := by
  simp [Gc]

lemma sum_G_add_Gc {M : Type*} [AddCommMonoid M] (s : ℕ) (f : Fin n → M) :
    ∑ i ∈ g.G s, f i + ∑ i ∈ g.Gc s, f i = ∑ i, f i :=
  Finset.sum_filter_add_sum_filter_not _ _ _

/-- `p_{t+1} = (1-ρ) p_t + Σ_j ω_{j,t} α_j`. -/
lemma pc_succ (s t : ℕ) : g.pc s (t + 1) = (1 - g.ρ) * g.pc s t + ∑ j, g.om j t * g.al s j := by
  unfold pc al
  rw [g.w_succ, inner_add_left, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_comm (g.u s)]

/-! ### Step 2 -/

section step2

variable {T ta tb : ℕ} {A : ℝ} (h : g.L12 T ta tb A)
include h

lemma L12.rho_le_one : g.ρ ≤ 1 := by
  have hγ := g.gamma_pos; have hγ1 := g.gamma_le_one; have hn := g.n_pos'
  have : g.γ ^ 2 / (272 * n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast g.n_pos
    nlinarith
  linarith [h.rho_le]

lemma L12.one_le_log_B : 1 ≤ log g.B := by
  rw [le_log_iff_exp_le g.B_pos]; exact h.B_ge_e

lemma L12.A_pos : 0 < A := by
  have := h.one_le_log_B; have := g.gamma_pos
  have : 0 < 128 * log g.B / g.γ := by positivity
  linarith [h.A_ge]

lemma L12.gA_ge : 128 * log g.B ≤ g.γ * A := by
  have hγ := g.gamma_pos
  have := h.A_ge
  rw [div_le_iff₀ hγ] at this
  linarith

variable {s : ℕ} (hsa : ta ≤ s) (hsb : s < tb)
include hsa hsb

lemma a_s_pos : 0 < g.a s := lt_of_lt_of_le h.A_pos (h.P2 s hsa hsb)

omit h hsa hsb in
lemma R_ge : g.a s ≤ g.R s := g.a_le_norm s

lemma R_pos : 0 < g.R s := lt_of_lt_of_le (g.a_s_pos h hsa hsb) (g.R_ge (s := s))

lemma u_norm : ‖g.u s‖ = 1 := by
  have hR := (g.R_pos h hsa hsb).ne'
  unfold R at hR
  rw [u, norm_smul, norm_inv]
  unfold R
  rw [norm_norm]
  exact inv_mul_cancel₀ hR

lemma w_s_eq : g.w s = g.R s • g.u s := by
  rw [u, smul_smul, mul_inv_cancel₀ (g.R_pos h hsa hsb).ne', one_smul]

lemma pc_s : g.pc s s = g.R s := by
  rw [pc, g.w_s_eq h hsa hsb, real_inner_smul_left, real_inner_self_eq_norm_sq,
    g.u_norm h hsa hsb]
  ring

lemma projU_w_s : projU (g.u s) (g.w s) = 0 := by
  rw [g.w_s_eq h hsa hsb, map_smul, projU_self (g.u_norm h hsa hsb), smul_zero]

lemma norm_Pe_le : ‖g.Pe s‖ ≤ 1 :=
  (norm_projU_le (g.u_norm h hsa hsb) _).trans g.sep.e₁_norm.le

omit h hsa hsb in
lemma al_eq (i : Fin n) : g.al s i = g.m i s / g.R s := by
  rw [al, u, real_inner_smul_left, m, real_inner_comm (g.w s)]
  field_simp

/-- `⟪e₁, u⟫ = a_s/R ∈ (0, 1]`. -/
lemma e1_u : 0 < ⟪g.e₁, g.u s⟫ ∧ ⟪g.e₁, g.u s⟫ ≤ 1 := by
  have hR := g.R_pos h hsa hsb
  have ha := g.a_s_pos h hsa hsb
  have heq : ⟪g.e₁, g.u s⟫ = g.a s / g.R s := by
    rw [u, real_inner_smul_right, a, real_inner_comm g.e₁]; field_simp
  rw [heq]
  exact ⟨by positivity, (div_le_one hR).2 (g.R_ge (s := s))⟩

variable (hnl : ∀ i, g.om i s < g.B / 4)
include hnl

omit h hsa hsb in
lemma m_s_pos (i : Fin n) : 0 < g.m i s := by
  apply pos_of_sig_lt_half
  have h1 := hnl i
  unfold om omg at h1
  have hB := g.B_pos
  have : sig (g.m i s) < 1 / 4 := by
    by_contra hc; push Not at hc; nlinarith
  linarith

/-- Step 2: every `α_i > 0`. -/
lemma al_pos (i : Fin n) : 0 < g.al s i := by
  rw [g.al_eq (s := s)]
  exact div_pos (g.m_s_pos hnl i) (g.R_pos h hsa hsb)

/-- Step 2: `α_i > γ/2` for `i ∉ 𝒢`. -/
lemma al_Gc {i : Fin n} (hi : i ∈ g.Gc s) : g.γ / 2 < g.al s i := by
  have hu := g.u_norm h hsa hsb
  have h1 := inner_split hu g.e₁ (g.z i)
  have h2 := (g.mem_Gc).1 hi
  have h3 := g.sep.sep i
  rw [real_inner_comm g.e₁ (g.z i)] at h3
  have h2' : ⟪projU (g.u s) g.e₁, projU (g.u s) (g.z i)⟫ < g.γ / 2 := h2
  have he := g.e1_u h hsa hsb
  have hal := g.al_pos h hsa hsb hnl i
  have h4 : ⟪g.e₁, g.u s⟫ * ⟪g.u s, g.z i⟫ ≤ g.al s i := by
    rw [← al]; exact mul_le_of_le_one_left hal.le he.2
  linarith

/-- Step 2: `m_{i,s} ≥ γ a_s/2` for `i ∉ 𝒢`. -/
lemma m_Gc_ge {i : Fin n} (hi : i ∈ g.Gc s) : g.γ * g.a s / 2 ≤ g.m i s := by
  have hR := g.R_pos h hsa hsb
  have h1 := g.al_Gc h hsa hsb hnl hi
  rw [g.al_eq (s := s), lt_div_iff₀ hR] at h1
  have h2 := g.R_ge (s := s)
  have hγ := g.gamma_pos
  nlinarith

/-- Step 2: `m_{i,s} ≥ 64 ln B` for `i ∉ 𝒢`. -/
lemma m_Gc_large {i : Fin n} (hi : i ∈ g.Gc s) : 64 * log g.B ≤ g.m i s := by
  have h1 := g.m_Gc_ge h hsa hsb hnl hi
  have h2 := h.gA_ge
  have h3 : g.γ * A ≤ g.γ * g.a s := mul_le_mul_of_nonneg_left (h.P2 s hsa hsb) g.gamma_pos.le
  linarith

lemma ok_s : g.Ok s s := ⟨hnl, fun i hi => by
  have := g.m_Gc_large h hsa hsb hnl hi
  have := h.one_le_log_B
  linarith⟩

omit hnl in
/-- Step 2: `𝒢` is a proper subset. -/
theorem G_ne_univ : ∃ i, i ∉ g.G s := by
  by_contra hall
  push Not at hall
  have hρ1 := h.rho_le_one
  have hγ := g.gamma_pos
  have hγ1 := g.gamma_le_one
  have ha := g.a_s_pos h hsa hsb
  have hu := g.u_norm h hsa hsb
  have hE := h.P3 s hsa hsb
  have hA := g.sumA_ge hρ1 (t := s)
  -- `0 = ⟪P e₁, P w_s⟫ = ⟪P e₁, P E_s⟫ + Σ A_i ⟪P e₁, P z_i⟫`
  have h0 : ⟪g.Pe s, projU (g.u s) (g.w s)⟫ = 0 := by
    rw [g.projU_w_s h hsa hsb, inner_zero_right]
  rw [g.w_decomp s, map_add, map_sum, inner_add_right, inner_sum] at h0
  have h1 : -‖g.Et s‖ ≤ ⟪g.Pe s, projU (g.u s) (g.Et s)⟫ := by
    have := abs_real_inner_le_norm (g.Pe s) (projU (g.u s) (g.Et s))
    have h2 : ‖g.Pe s‖ * ‖projU (g.u s) (g.Et s)‖ ≤ 1 * ‖g.Et s‖ :=
      mul_le_mul (g.norm_Pe_le h hsa hsb) (norm_projU_le hu _) (norm_nonneg _) zero_le_one
    linarith [neg_abs_le ⟪g.Pe s, projU (g.u s) (g.Et s)⟫]
  have h2 : g.γ / 2 * ∑ i, g.Ac i s ≤ ∑ i, ⟪g.Pe s, projU (g.u s) (g.Ac i s • g.z i)⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, real_inner_smul_right, mul_comm]
    exact mul_le_mul_of_nonneg_left ((g.mem_G).1 (hall i)) (g.Ac_nonneg hρ1 i s)
  have h3 : g.γ / 2 * (g.a s - ‖g.Et s‖) ≤ g.γ / 2 * ∑ i, g.Ac i s :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  -- `0 ≥ γ a_s (1/2 - γ/32 - 1/16) > 0`
  have h4 : g.γ / 2 * (g.γ * g.a s / 16) ≤ g.γ * g.a s / 32 := by
    have : g.γ / 2 * (g.γ * g.a s / 16) = g.γ * (g.γ * g.a s) / 32 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hγ1 (by positivity : (0 : ℝ) ≤ g.γ * g.a s)
    linarith
  have h5 : 0 < g.γ * g.a s := by positivity
  nlinarith

omit hnl in
lemma G_card_lt : (g.G s).card < n := by
  obtain ⟨i, hi⟩ := g.G_ne_univ h hsa hsb
  have : g.G s ⊂ Finset.univ := Finset.ssubset_univ_iff.2 fun h' => hi (h' ▸ Finset.mem_univ i)
  simpa using Finset.card_lt_card this

end step2

/-! ### Step 3: the block is an auxiliary process -/

section step3

variable {T ta tb : ℕ} {A : ℝ} (h : g.L12 T ta tb A) {s : ℕ} (hsa : ta ≤ s) (hsb : s < tb)

include h in
/-- Outside samples carry weight at most `B⁻⁶` inside a block. -/
lemma sum_Gc_le {t : ℕ} (hok : g.Ok s t) : ∑ i ∈ g.Gc s, g.om i t ≤ 1 / g.B ^ 6 := by
  have hB := g.B_pos
  calc ∑ i ∈ g.Gc s, g.om i t ≤ ∑ _i ∈ g.Gc s, g.B / g.B ^ 8 :=
        Finset.sum_le_sum fun i hi => omg_le_of_ge hB 8 (by push_cast; exact (hok.2 i hi).le)
    _ = (g.Gc s).card * (g.B / g.B ^ 8) := by simp
    _ ≤ n * (g.B / g.B ^ 8) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    _ ≤ g.B * (g.B / g.B ^ 8) := mul_le_mul_of_nonneg_right h.B_ge_n (by positivity)
    _ = 1 / g.B ^ 6 := by field_simp

include h in
/-- The retained mass is at least `γ²/32` inside a block. -/
lemma sum_G_ge {t : ℕ} (ht : t < T) (hok : g.Ok s t) : g.γ ^ 2 / 32 ≤ ∑ i ∈ g.G s, g.om i t := by
  have h1 := g.sum_Gc_le h hok
  have h2 := g.sum_G_add_Gc s (fun i => g.om i t)
  have h3 := h.outside t ht
  unfold Pt at h3
  linarith [h.B6]

include h hsa hsb in
lemma G_nonempty (hnl : ∀ i, g.om i s < g.B / 4) : (g.G s).Nonempty := by
  have h1 := g.sum_G_ge h (lt_of_lt_of_le hsb h.tb_le) (g.ok_s h hsa hsb hnl)
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, Finset.sum_empty] at h1
  have := g.gamma_pos
  have : 0 < g.γ ^ 2 / 32 := by positivity
  linarith

include h hsa hsb in
lemma Pe_ne (hnl : ∀ i, g.om i s < g.B / 4) : g.Pe s ≠ 0 := by
  obtain ⟨i, hi⟩ := g.G_nonempty h hsa hsb hnl
  intro h0
  have := (g.mem_G).1 hi
  rw [h0, inner_zero_left] at this
  have := g.gamma_pos
  linarith

/-- The `j`-th element of `𝒢`. -/
noncomputable def embG (s : ℕ) (j : Fin (g.G s).card) : Fin n :=
  ((g.G s).equivFin.symm j : Fin n)

lemma embG_mem (s : ℕ) (j : Fin (g.G s).card) : g.embG s j ∈ g.G s :=
  ((g.G s).equivFin.symm j).2

lemma sum_embG {M : Type*} [AddCommMonoid M] (s : ℕ) (f : Fin n → M) :
    ∑ j, f (g.embG s j) = ∑ i ∈ g.G s, f i := by
  rw [← Finset.sum_coe_sort (g.G s) f]
  exact Equiv.sum_comp (g.G s).equivFin.symm (fun i => f i)

/-- The margins of the block process are those of the trajectory. -/
lemma blockM {s : ℕ} (hu : ‖g.u s‖ = 1) (i : Fin n) (t : ℕ) :
    g.al s i * g.pc s t + ⟪projU (g.u s) (g.w t), projU (g.u s) (g.z i)⟫ = g.m i t := by
  rw [m, real_inner_comm (g.w t) (g.z i), inner_split hu (g.w t) (g.z i), pc, al]
  ring

variable {t1 : ℕ} (ht1 : t1 ≤ T) (hok : ∀ t, s ≤ t → t < t1 → g.Ok s t)

include h hsa hsb ht1 hok

/-- Step 3: the block started at `s`, as an auxiliary process on the samples in `𝒢` with
parameters `(|𝒢|, γ/2, γ²/32, 17n/γ, 1)`, over the window `[s, t₁]`. -/
noncomputable def block (hnl : ∀ i, g.om i s < g.B / 4) :
    AuxProcess E (g.G s).card (g.γ / 2) (g.γ ^ 2 / 32) (17 * n / g.γ) 1 where
  y j := projU (g.u s) (g.z (g.embG s j))
  vstar := ‖g.Pe s‖⁻¹ • g.Pe s
  B := g.B
  ρ := g.ρ
  T := t1 - s
  H j k := g.al s (g.embG s j) * g.pc s (s + k)
  x k := projU (g.u s) (g.w (s + k))
  e k := ∑ i ∈ g.Gc s, g.om i (s + k) • projU (g.u s) (g.z i)
  mu_pos := by have := g.gamma_pos; positivity
  cl_pos := by have := g.gamma_pos; positivity
  Q_pos := by have := g.gamma_pos; have := g.n_pos'; positivity
  Eb_nonneg := zero_le_one
  B_ge := h.B_ge_e
  rho_nonneg := g.rho_nonneg
  norm_y j := (norm_projU_le (g.u_norm h hsa hsb) _).trans (g.sep.norm_le _)
  norm_vstar := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (g.Pe_ne h hsa hsb hnl))]
  margin j := by
    have hn := norm_pos_iff.2 (g.Pe_ne h hsa hsb hnl)
    have hle := g.norm_Pe_le h hsa hsb
    have h1 := (g.mem_G).1 (g.embG_mem s j)
    have hγ := g.gamma_pos
    rw [real_inner_smul_left]
    have : 1 ≤ ‖g.Pe s‖⁻¹ := (one_le_inv₀ hn).2 hle
    nlinarith
  H_zero j := by
    simp only [add_zero]
    rw [g.pc_s h hsa hsb]
    exact mul_nonneg (g.al_pos h hsa hsb hnl _).le (g.R_pos h hsa hsb).le
  H_step j k hk := by
    rw [show s + (k + 1) = s + k + 1 by omega, g.pc_succ]
    have hal := g.al_pos h hsa hsb hnl (g.embG s j)
    have hsum : 0 ≤ ∑ i, g.om i (s + k) * g.al s i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (g.om_pos i _).le (g.al_pos h hsa hsb hnl i).le
    have := mul_le_mul_of_nonneg_left
      (show (1 - g.ρ) * g.pc s (s + k) ≤ (1 - g.ρ) * g.pc s (s + k) +
        ∑ i, g.om i (s + k) * g.al s i by linarith) hal.le
    linarith
  x_zero := by simp only [add_zero]; exact g.projU_w_s h hsa hsb
  x_step k hk := by
    have hu := g.u_norm h hsa hsb
    have hsum : ∑ j, omg g.B (g.al s (g.embG s j) * g.pc s (s + k) +
        ⟪projU (g.u s) (g.w (s + k)), projU (g.u s) (g.z (g.embG s j))⟫) •
          projU (g.u s) (g.z (g.embG s j)) =
        ∑ i ∈ g.G s, g.om i (s + k) • projU (g.u s) (g.z i) := by
      simp only [g.blockM hu]
      exact g.sum_embG s (fun i => g.om i (s + k) • projU (g.u s) (g.z i))
    rw [hsum]
    have hall := g.sum_G_add_Gc s (fun i => g.om i (s + k) • projU (g.u s) (g.z i))
    rw [show s + (k + 1) = s + k + 1 by omega, g.w_succ, map_add, map_smul, map_sum]
    simp only [map_smul] at hall ⊢
    rw [← hall]
  om_lt j k hk := by
    rw [g.blockM (g.u_norm h hsa hsb)]
    exact (hok (s + k) (by omega) (by omega)).1 _
  c_ge k hk := by
    simp only [g.blockM (g.u_norm h hsa hsb)]
    rw [show ∑ j, omg g.B (g.m (g.embG s j) (s + k)) = ∑ j, g.om (g.embG s j) (s + k) from rfl,
      g.sum_embG s (fun i => g.om i (s + k))]
    exact g.sum_G_ge h (by omega) (hok (s + k) (by omega) (by omega))
  x_le k hk := by
    have hγ := g.gamma_pos
    have hn := g.n_pos'
    refine (norm_projU_le (g.u_norm h hsa hsb) _).trans ((h.P1 _ (by omega) (by omega)).trans ?_)
    rw [g.eta_eq]
    apply le_of_eq; field_simp
  e_le k hk := by
    have hu := g.u_norm h hsa hsb
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
      (g.sum_Gc_le h (hok (s + k) (by omega) (by omega))))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (g.om_pos i _)]
    exact mul_le_of_le_one_right (g.om_pos i _).le ((norm_projU_le hu _).trans (g.sep.norm_le i))

lemma block_T (hnl : ∀ i, g.om i s < g.B / 4) : (g.block h hsa hsb ht1 hok hnl).T = t1 - s := rfl

lemma block_B (hnl : ∀ i, g.om i s < g.B / 4) : (g.block h hsa hsb ht1 hok hnl).B = g.B := rfl

lemma block_rho (hnl : ∀ i, g.om i s < g.B / 4) : (g.block h hsa hsb ht1 hok hnl).ρ = g.ρ := rfl

/-- Step 3, rank: the block has rank at most `r - 1`. -/
theorem block_r (hnl : ∀ i, g.om i s < g.B / 4) : (g.block h hsa hsb ht1 hok hnl).r + 1 ≤ g.r := by
  have hu := g.u_norm h hsa hsb
  have huV : g.u s ∈ g.V := Submodule.smul_mem _ _ (g.w_mem_V h.w0_mem s)
  have hle : (g.block h hsa hsb ht1 hok hnl).V ≤ g.V.map (projU (g.u s)) := by
    apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_map_of_mem (g.z_mem_V _)
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_map_projU hu huV
  unfold AuxProcess.r Traj.r
  omega

end step3

/-! ### The end of a block -/

/-- **A block** (Steps 2–3, with the bootstrap). If every auxiliary process with fewer
than `n` samples, the same `B` and `ρ`, `ρT ≤ 1/2` and rank below `r` lasts at most `ℓ`
steps, and `ρℓ ≤ γ²/(272n)`, then the block started at a non-large `s ∈ [t_a, t_b)` ends at
some `σ ≤ min(T, s + ℓ)`, with no large step and outside margins above `8 ln B` on
`[s, σ)`, and `σ = T`, or `σ` is a return or a large step. -/
theorem block_end {T ta tb : ℕ} {A : ℝ} (h : g.L12 T ta tb A) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hρℓ : g.ρ * ℓ ≤ g.γ ^ 2 / (272 * n))
    (hsub : ∀ (m' : ℕ) (q : AuxProcess E m' (g.γ / 2) (g.γ ^ 2 / 32) (17 * n / g.γ) 1),
      m' < n → q.B = g.B → q.ρ = g.ρ → q.ρ * q.T ≤ 1 / 2 → q.r + 1 ≤ g.r → (q.T : ℝ) ≤ ℓ)
    {s : ℕ} (hsa : ta ≤ s) (hsb : s < tb) (hnl : ∀ i, g.om i s < g.B / 4) :
    ∃ σ, s < σ ∧ σ ≤ T ∧ ((σ - s : ℕ) : ℝ) ≤ ℓ ∧ (∀ t, s ≤ t → t < σ → g.Ok s t) ∧
      (σ = T ∨ (σ < T ∧ ((∃ i ∈ g.Gc s, g.m i σ ≤ 8 * log g.B) ∨ g.Large σ))) := by
  classical
  have hγ := g.gamma_pos
  have hγ1 := g.gamma_le_one
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast g.n_pos
  have hsT : s < T := lt_of_lt_of_le hsb h.tb_le
  -- the stopping time
  have hex : ∃ t, s < t ∧ (t = T ∨ g.Large t ∨ ∃ i ∈ g.Gc s, g.m i t ≤ 8 * log g.B) :=
    ⟨T, hsT, Or.inl rfl⟩
  set σ := Nat.find hex with hσ
  have hσspec := Nat.find_spec hex
  rw [← hσ] at hσspec
  have hσT : σ ≤ T := by rw [hσ]; exact Nat.find_min' hex ⟨hsT, Or.inl rfl⟩
  have hokσ : ∀ t, s ≤ t → t < σ → g.Ok s t := by
    intro t hst htσ
    rcases hst.eq_or_lt with heq | hlt
    · subst heq; exact g.ok_s h hsa hsb hnl
    · have := Nat.find_min hex (by rw [← hσ]; exact htσ)
      push Not at this
      obtain ⟨_, h2, h3⟩ := this hlt
      refine ⟨fun i => ?_, fun i hi => h3 i hi⟩
      by_contra hc; push Not at hc
      exact h2 ⟨i, hc⟩
  -- the window `[s, min(σ, s + K)]`
  set K := ⌊ℓ⌋₊ + 1 with hK
  set t1 := min σ (s + K) with ht1
  have hKℓ : (K : ℝ) ≤ ℓ + 1 := by rw [hK]; push_cast; linarith [Nat.floor_le hℓ]
  have ht1T : t1 ≤ T := by omega
  have hok1 : ∀ t, s ≤ t → t < t1 → g.Ok s t := fun t h1 h2 => hokσ t h1 (by omega)
  have hlen : ((t1 - s : ℕ) : ℝ) ≤ ℓ := by
    have hqT : (g.block h hsa hsb ht1T hok1 hnl).ρ * (g.block h hsa hsb ht1T hok1 hnl).T ≤ 1 / 2 := by
      rw [g.block_rho, g.block_T]
      have h1 : ((t1 - s : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : t1 - s ≤ K)
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hKℓ) g.rho_nonneg
      have h3 : g.γ ^ 2 / (272 * n) ≤ 1 / 272 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have h4 := h.rho_le
      nlinarith
    have h1 := hsub (g.G s).card (g.block h hsa hsb ht1T hok1 hnl)
      (g.G_card_lt h hsa hsb) (g.block_B h hsa hsb ht1T hok1 hnl)
      (g.block_rho h hsa hsb ht1T hok1 hnl) hqT (g.block_r h hsa hsb ht1T hok1 hnl)
    rwa [g.block_T] at h1
  have hlt : ((t1 - s : ℕ) : ℝ) < K := by
    rw [hK]; push_cast; linarith [Nat.lt_floor_add_one ℓ]
  have hσ1 : t1 = σ := by
    have : t1 - s < K := by exact_mod_cast hlt
    omega
  refine ⟨σ, hσspec.1, hσT, by rw [← hσ1]; exact hlen, hokσ, ?_⟩
  rcases hσspec.2 with h1 | h1 | h1
  · exact Or.inl h1
  · rcases hσT.eq_or_lt with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2, Or.inr h1⟩
  · rcases hσT.eq_or_lt with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2, Or.inl h1⟩

end Traj

end LogReg
