/-
Section 7, Lemma 11, Steps 4–6 and 8: one phase of the process.

Fix `s < T` with `b_s = ⟪x_s, v⋆⟫ ≥ A_μ ln B`, `A_μ = 16/μ`. With `x̃_s = P_{v⋆} x_s`,
`R = ‖x̃_s‖`, `u = x̃_s/R`, `κ = μ b_s/(4R)`, `α_i = ⟪u, y_i⟫` and `S = {i : α_i ≤ -κ}`:

* Step 4: `R > μ b_s/4` (`R_gt`).
* Step 5: `S` is nonempty (`S_nonempty`) and proper (`S_card_lt`).
* Step 6: on a window `[s, t₁)` on which the stopping rule has not fired and `ρ(t₁-s) ≤ δ_μ`,
  `0 < p_t ≤ R` (`pc_bounds`), the samples outside `S` carry weight `≤ B⁻⁶`, those in `S`
  carry weight `≥ c/2`, and `ν_t ≤ -κc/4` (`nu_le`).
* Step 8: if the stopping rule fires at `σ < T` and `ρ(σ-s) ≤ δ_μ`, then
  `b_σ ≥ (1 + μ²/16) b_s` (`b_growth`).

The thresholds on `B` used here are collected in `Big`.
-/
import LogReg.AuxGeom

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

namespace AuxProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {μ cl Q Eb : ℝ} (p : AuxProcess E m μ cl Q Eb)

/-- The thresholds on `B` used in Steps 2–8 (all hold once `B` is large). -/
structure Big (p : AuxProcess E m μ cl Q Eb) : Prop where
  B_ge_m : (m : ℝ) ≤ p.B
  step4 : m / p.B ^ 11 < cl
  step6a : 1 / p.B ^ 6 ≤ cl / 2
  step6b : (Eb + 1) * Q ≤ cl * p.B ^ 5
  step5 : D μ cl Q Eb / p.B ^ 5 < 4
  step8 : 4 * D μ cl Q Eb / p.B ^ 5 ≤ μ
  hE : Eb / p.B ^ 6 ≤ μ * cl / 2

/-! ### Basic facts -/

lemma mu_le_one (q : AuxProcess E m μ cl Q Eb) (hm : 0 < m) : μ ≤ 1 := by
  have h := q.margin ⟨0, hm⟩
  have h2 := real_inner_le_norm q.vstar (q.y ⟨0, hm⟩)
  rw [q.norm_vstar, one_mul] at h2
  linarith [q.norm_y ⟨0, hm⟩]

lemma abs_inner_y_le {v : E} (hv : ‖v‖ ≤ 1) (i : Fin m) : |⟪v, p.y i⟫| ≤ 1 := by
  calc |⟪v, p.y i⟫| ≤ ‖v‖ * ‖p.y i‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul hv (p.norm_y i) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma neg_norm_le_inner_y (v : E) (i : Fin m) : -‖v‖ ≤ ⟪v, p.y i⟫ := by
  have h1 := abs_real_inner_le_norm v (p.y i)
  have h2 : ‖v‖ * ‖p.y i‖ ≤ ‖v‖ := mul_le_of_le_one_right (norm_nonneg _) (p.norm_y i)
  have := neg_abs_le ⟪v, p.y i⟫
  linarith

lemma exp_neg_log_mul (k : ℕ) : exp (-(k * log p.B)) = 1 / p.B ^ k := by
  rw [exp_neg, ← log_pow, exp_log (pow_pos p.B_pos k), one_div]

/-- `M_{i,t} ≥ k ln B` gives `ω_{i,t} ≤ B/B^k`. -/
lemma om_le_of_M (i : Fin m) (t : ℕ) (k : ℕ) (h : k * log p.B ≤ p.M i t) :
    p.om i t ≤ p.B / p.B ^ k := by
  unfold om omg
  have h1 := sig_le_exp_neg (p.M i t)
  have h2 : exp (-p.M i t) ≤ exp (-(k * log p.B)) := exp_le_exp.2 (by linarith)
  rw [p.exp_neg_log_mul] at h2
  calc p.B * sig (p.M i t) ≤ p.B * (1 / p.B ^ k) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) p.B_pos.le
    _ = p.B / p.B ^ k := by ring

/-- Step 4: if all margins at a time `t < T` are at least `12 ln B`, then `c_t < c`,
contradicting (A3). -/
lemma no_all_large (hb : p.Big) {t : ℕ} (ht : t < p.T) (h : ∀ i, 12 * log p.B ≤ p.M i t) :
    False := by
  have hB := p.B_pos
  have hc : p.c t ≤ m * (p.B / p.B ^ 12) := by
    calc p.c t = ∑ i, p.om i t := rfl
      _ ≤ ∑ _i : Fin m, p.B / p.B ^ 12 :=
          Finset.sum_le_sum fun i _ => p.om_le_of_M i t 12 (by push_cast; exact h i)
      _ = m * (p.B / p.B ^ 12) := by simp
  have e : (m : ℝ) * (p.B / p.B ^ 12) = m / p.B ^ 11 := by field_simp
  have := p.c_ge' ht
  linarith [hb.step4]

/-! ### The phase quantities -/

/-- The separator coordinate `b_t = ⟪x_t, v⋆⟫`. -/
noncomputable def b (t : ℕ) : ℝ := ⟪p.x t, p.vstar⟫

/-- `x̃_s = x_s - ⟪v⋆, x_s⟫ v⋆`. -/
noncomputable def xt (s : ℕ) : E := projU p.vstar (p.x s)

/-- `R = ‖x̃_s‖`. -/
noncomputable def R (s : ℕ) : ℝ := ‖p.xt s‖

/-- `u = x̃_s / R`. -/
noncomputable def u (s : ℕ) : E := (p.R s)⁻¹ • p.xt s

/-- `κ = μ b_s / (4R)`. -/
noncomputable def kap (s : ℕ) : ℝ := μ * p.b s / (4 * p.R s)

/-- `α_i = ⟪u, y_i⟫`. -/
noncomputable def al (s : ℕ) (i : Fin m) : ℝ := ⟪p.u s, p.y i⟫

/-- `S = {i : α_i ≤ -κ}`. -/
noncomputable def S (s : ℕ) : Finset (Fin m) := Finset.univ.filter fun i => p.al s i ≤ -p.kap s

/-- The complement of `S`. -/
noncomputable def Sc (s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => ¬ p.al s i ≤ -p.kap s

/-- `p_t = ⟪x_t, u⟫`. -/
noncomputable def pc (s t : ℕ) : ℝ := ⟪p.x t, p.u s⟫

/-- `ζ_t = P_u P_{v⋆} x_t`, the part of `x_t` orthogonal to `v⋆` and `u`. -/
noncomputable def zeta (s t : ℕ) : E := projU (p.u s) (projU p.vstar (p.x t))

/-- `ν_t = Σ_i ω_{i,t} α_i + ⟪e_t, u⟫`, the unregularized increment of `p`. -/
noncomputable def nu (s t : ℕ) : ℝ := ∑ i, p.om i t * p.al s i + ⟪p.e t, p.u s⟫

/-- The stopping rule has not fired at `t`: `p_t > 0` and `‖ζ_t‖ < μ b_t/8`. -/
def Good (s t : ℕ) : Prop := 0 < p.pc s t ∧ ‖p.zeta s t‖ < μ * p.b t / 8

lemma sum_S_add_Sc (s : ℕ) (f : Fin m → ℝ) :
    ∑ i ∈ p.S s, f i + ∑ i ∈ p.Sc s, f i = ∑ i, f i :=
  Finset.sum_filter_add_sum_filter_not _ _ _

lemma mem_S {s : ℕ} {i : Fin m} : i ∈ p.S s ↔ p.al s i ≤ -p.kap s := by simp [S]

lemma mem_Sc {s : ℕ} {i : Fin m} : i ∈ p.Sc s ↔ -p.kap s < p.al s i := by simp [Sc]

lemma vstar_xt (s : ℕ) : ⟪p.vstar, p.xt s⟫ = 0 := inner_projU_right p.norm_vstar _

lemma x_eq_xt (t : ℕ) : p.x t = ⟪p.vstar, p.x t⟫ • p.vstar + p.xt t := by
  rw [xt, projU_apply]; abel

lemma b_comm (t : ℕ) : ⟪p.vstar, p.x t⟫ = p.b t := real_inner_comm _ _

lemma inner_x_y_split (t : ℕ) (i : Fin m) :
    ⟪p.x t, p.y i⟫ = p.b t * ⟪p.vstar, p.y i⟫ + ⟪p.xt t, p.y i⟫ := by
  conv_lhs => rw [p.x_eq_xt t]
  rw [inner_add_left, real_inner_smul_left, p.b_comm]

lemma R_le (s : ℕ) : p.R s ≤ ‖p.x s‖ := norm_projU_le p.norm_vstar _

lemma pc_succ (s : ℕ) {t : ℕ} (ht : t < p.T) :
    p.pc s (t + 1) = (1 - p.ρ) * p.pc s t + p.nu s t := by
  unfold pc nu
  rw [p.x_succ ht, inner_add_left, real_inner_smul_left, g, inner_add_left, sum_inner]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, al, real_inner_comm (p.u s) (p.y i)]

/-! ### Step 4 and the phase geometry -/

section phase

variable (hρT : p.ρ * p.T ≤ 1 / 2) (hb : p.Big) {s : ℕ} (hs : s < p.T)
  (hbs : 16 / μ * log p.B ≤ p.b s)

include hbs in
lemma b_s_pos : 0 < p.b s := by
  have := p.one_le_log_B; have := p.mu_pos
  have : 0 < 16 / μ * log p.B := by positivity
  linarith

include hbs in
lemma mu_b_s_ge : 16 * log p.B ≤ μ * p.b s := by
  have hμ := p.mu_pos
  have := mul_le_mul_of_nonneg_left hbs hμ.le
  have e : μ * (16 / μ * log p.B) = 16 * log p.B := by field_simp
  linarith

include hρT hb hs hbs in
/-- Step 4: `R = ‖x̃_s‖ > μ b_s/4`. -/
theorem R_gt : μ * p.b s / 4 < p.R s := by
  by_contra hc
  push Not at hc
  have hμ := p.mu_pos
  have hbpos := p.b_s_pos hbs
  have hμb := p.mu_b_s_ge hbs
  refine p.no_all_large hb hs fun i => ?_
  have hH := p.H_nonneg hρT i s hs.le
  have h1 := p.inner_x_y_split s i
  have h2 : -(p.R s) ≤ ⟪p.xt s, p.y i⟫ := p.neg_norm_le_inner_y _ i
  have h3 : p.b s * μ ≤ p.b s * ⟪p.vstar, p.y i⟫ :=
    mul_le_mul_of_nonneg_left (p.margin i) hbpos.le
  unfold M
  linarith

include hρT hb hs hbs in
lemma R_pos : 0 < p.R s := by
  have := p.R_gt hρT hb hs hbs
  have := p.b_s_pos hbs
  have := p.mu_pos
  have : 0 < μ * p.b s / 4 := by positivity
  linarith

include hρT hb hs hbs in
lemma u_norm : ‖p.u s‖ = 1 := by
  have h := (p.R_pos hρT hb hs hbs).ne'
  unfold R at h
  rw [u, norm_smul, norm_inv]
  unfold R
  rw [norm_norm, inv_mul_cancel₀ h]

include hρT hb hs hbs in
lemma xt_eq : p.xt s = p.R s • p.u s := by
  rw [u, smul_smul, mul_inv_cancel₀ (p.R_pos hρT hb hs hbs).ne', one_smul]

lemma vstar_u (s : ℕ) : ⟪p.vstar, p.u s⟫ = 0 := by
  rw [u, real_inner_smul_right, p.vstar_xt, mul_zero]

lemma u_vstar (s : ℕ) : ⟪p.u s, p.vstar⟫ = 0 := by
  rw [real_inner_comm]; exact p.vstar_u s

include hρT hb hs hbs in
lemma x_s_eq : p.x s = p.b s • p.vstar + p.R s • p.u s := by
  conv_lhs => rw [p.x_eq_xt s]
  rw [p.b_comm, p.xt_eq hρT hb hs hbs]

include hρT hb hs hbs in
lemma pc_s : p.pc s s = p.R s := by
  rw [pc, p.x_s_eq hρT hb hs hbs, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    p.vstar_u, real_inner_self_eq_norm_sq, p.u_norm hρT hb hs hbs]
  ring

include hρT hb hs hbs in
lemma zeta_s : p.zeta s s = 0 := by
  rw [zeta, ← xt, p.xt_eq hρT hb hs hbs, map_smul, projU_self (p.u_norm hρT hb hs hbs),
    smul_zero]

/-- `x_t = b_t v⋆ + p_t u + ζ_t`. -/
lemma x_decomp (t : ℕ) : p.x t = p.b t • p.vstar + p.pc s t • p.u s + p.zeta s t := by
  have := decomp_orth (p.u_vstar s) (p.x t)
  rw [p.b_comm, real_inner_comm] at this
  exact this

lemma inner_x_y3 (t : ℕ) (i : Fin m) :
    ⟪p.x t, p.y i⟫ = p.b t * ⟪p.vstar, p.y i⟫ + p.pc s t * p.al s i + ⟪p.zeta s t, p.y i⟫ := by
  conv_lhs => rw [p.x_decomp (s := s) t]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, al]

include hρT hb hs hbs in
lemma kap_pos : 0 < p.kap s := by
  have := p.R_pos hρT hb hs hbs; have := p.b_s_pos hbs; have := p.mu_pos
  unfold kap; positivity

include hρT hb hs hbs in
lemma R_kap : p.R s * p.kap s = μ * p.b s / 4 := by
  have := (p.R_pos hρT hb hs hbs).ne'
  unfold kap; field_simp

include hρT hb hs hbs in
lemma al_le_one (i : Fin m) : p.al s i ≤ 1 :=
  (abs_le.1 (p.abs_inner_y_le (p.u_norm hρT hb hs hbs).le i)).2

include hρT hb hs hbs in
/-- `(E+1)B⁻⁶ ≤ κc/4`, from `κ ≥ 4 ln B/(QB)`. -/
lemma kap_big : (Eb + 1) / p.B ^ 6 ≤ p.kap s * cl / 4 := by
  have hB := p.B_pos
  have hR := p.R_pos hρT hb hs hbs
  have hcl := p.cl_pos
  have hQ := p.Q_pos
  have hμb := p.mu_b_s_ge hbs
  have hlog := p.one_le_log_B
  have hRQ : p.R s ≤ Q * p.B := (p.R_le s).trans (p.x_le s hs)
  have h1 : (Eb + 1) / p.B ^ 6 ≤ cl / (Q * p.B) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hb.step6b hB.le
    nlinarith
  have h2 : cl / (Q * p.B) ≤ p.kap s * cl / 4 := by
    unfold kap
    rw [div_le_iff₀ (by positivity)]
    have h3 : 16 * p.R s ≤ μ * p.b s * (Q * p.B) := by nlinarith
    have e : μ * p.b s / (4 * p.R s) * cl / 4 * (Q * p.B) =
        cl * (μ * p.b s * (Q * p.B)) / (16 * p.R s) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

include hρT hb hs hbs in
/-- Step 5: `S` is nonempty. -/
theorem S_nonempty : (p.S s).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hμ := p.mu_pos
  have hbpos := p.b_s_pos hbs
  have hμb := p.mu_b_s_ge hbs
  have hR := p.R_pos hρT hb hs hbs
  have hRk := p.R_kap hρT hb hs hbs
  refine p.no_all_large hb hs fun i => ?_
  have hi : i ∉ p.S s := by rw [hne]; simp
  rw [p.mem_S] at hi
  push Not at hi
  have hH := p.H_nonneg hρT i s hs.le
  have h1 := p.inner_x_y_split s i
  have h2 : ⟪p.xt s, p.y i⟫ = p.R s * p.al s i := by
    rw [p.xt_eq hρT hb hs hbs, real_inner_smul_left, al]
  have h3 : p.R s * (-p.kap s) ≤ p.R s * p.al s i := mul_le_mul_of_nonneg_left hi.le hR.le
  have h4 : p.b s * μ ≤ p.b s * ⟪p.vstar, p.y i⟫ :=
    mul_le_mul_of_nonneg_left (p.margin i) hbpos.le
  unfold M
  nlinarith

include hρT hb hs hbs in
/-- Step 5: `S` is proper. -/
theorem S_ne_univ : ∃ i, i ∉ p.S s := by
  by_contra hall
  push Not at hall
  have hk := p.kap_pos hρT hb hs hbs
  have hal : ∀ i, p.al s i ≤ 0 := fun i => by have := (p.mem_S).1 (hall i); linarith
  have h1ρ := p.one_sub_rho_nonneg hρT (by omega)
  have hun := p.unroll 0 s (by omega)
  simp only [zero_add, p.x_zero, smul_zero] at hun
  have hg : ∀ j, ⟪p.g j, p.u s⟫ ≤ ⟪p.e j, p.u s⟫ := by
    intro j
    rw [g, inner_add_left, sum_inner]
    have : ∑ i, ⟪p.om i j • p.y i, p.u s⟫ ≤ 0 := Finset.sum_nonpos fun i _ => by
      rw [real_inner_smul_left, real_inner_comm (p.u s) (p.y i)]
      exact mul_nonpos_of_nonneg_of_nonpos (p.om_pos i j).le (hal i)
    linarith
  have hsum : ⟪∑ j ∈ Finset.range s, (1 - p.ρ) ^ (s - 1 - j) • p.g j, p.u s⟫ ≤
      ⟪∑ j ∈ Finset.range s, (1 - p.ρ) ^ (s - 1 - j) • p.e j, p.u s⟫ := by
    rw [sum_inner, sum_inner]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hg j) (pow_nonneg h1ρ _)
  have hnorm : ⟪∑ j ∈ Finset.range s, (1 - p.ρ) ^ (s - 1 - j) • p.e j, p.u s⟫ ≤
      D μ cl Q Eb / p.B ^ 5 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [p.u_norm hρT hb hs hbs, mul_one]
    have := p.disc_err_le hb.hE hρT 0 s (by omega)
    simpa using this
  have hR := p.pc_s hρT hb hs hbs
  rw [pc, hun] at hR
  have hRgt := p.R_gt hρT hb hs hbs
  have hμb := p.mu_b_s_ge hbs
  have hlog := p.one_le_log_B
  linarith [hb.step5]

include hρT hb hs hbs in
lemma S_card_lt : (p.S s).card < m := by
  obtain ⟨i, hi⟩ := p.S_ne_univ hρT hb hs hbs
  have : p.S s ⊂ Finset.univ := Finset.ssubset_univ_iff.2 fun h => hi (h ▸ Finset.mem_univ i)
  simpa using Finset.card_lt_card this

/-! ### Step 6 -/

section step6

variable {t1 : ℕ} (ht1 : t1 ≤ p.T) (hgood : ∀ t, s < t → t < t1 → p.Good s t)
  (hρ1 : p.ρ * ((t1 - s : ℕ) : ℝ) ≤ μ ^ 2 / 64)

include hρT hb hbs ht1 hρ1 in
/-- `b_t ≥ (1-δ_μ) b_s` on the window. -/
lemma b_lower {t : ℕ} (hst : s ≤ t) (ht : t ≤ t1) : (1 - μ ^ 2 / 64) * p.b s ≤ p.b t := by
  have hk : s + (t - s) ≤ p.T := by omega
  have h1 := p.coord_mono hb.hE hρT p.norm_vstar.le p.margin s (t - s) hk
  rw [show s + (t - s) = t by omega] at h1
  have h2 := p.one_sub_le_pow hρT (k := t - s) (by omega)
  have h3 : ((t - s : ℕ) : ℝ) * p.ρ ≤ μ ^ 2 / 64 := by
    have : ((t - s : ℕ) : ℝ) ≤ ((t1 - s : ℕ) : ℝ) := by exact_mod_cast (by omega : t - s ≤ t1 - s)
    nlinarith [p.rho_nonneg]
  have hbpos := p.b_s_pos hbs
  have h4 : (1 - μ ^ 2 / 64) * p.b s ≤ (1 - p.ρ) ^ (t - s) * p.b s :=
    mul_le_mul_of_nonneg_right (by linarith) hbpos.le
  unfold b at *
  linarith

include hρT hb hs hbs hgood in
lemma zeta_lt {t : ℕ} (hst : s ≤ t) (ht : t < t1) (hbt : 0 < p.b t) :
    ‖p.zeta s t‖ < μ * p.b t / 8 := by
  rcases hst.eq_or_lt with h | h
  · subst h; rw [p.zeta_s hρT hb hs hbs, norm_zero]; have := p.mu_pos; positivity
  · exact (hgood t h ht).2

include hρT hb hs hbs ht1 hgood hρ1 in
/-- Step 6: the samples outside `S` have margins `≥ 8 ln B`. -/
lemma M_out {t : ℕ} (hst : s ≤ t) (ht : t < t1) (hp : 0 < p.pc s t ∧ p.pc s t ≤ p.R s)
    {i : Fin m} (hi : i ∈ p.Sc s) : 8 * log p.B ≤ p.M i t := by
  have hμ := p.mu_pos
  have hm := p.m_pos (by omega)
  have hμ1 := p.mu_le_one hm
  have hbpos := p.b_s_pos hbs
  have hμb := p.mu_b_s_ge hbs
  have hbt := p.b_lower hρT hb hbs ht1 hρ1 hst ht.le
  have hδ : 63 / 64 ≤ 1 - μ ^ 2 / 64 := by nlinarith
  have hbt0 : 0 < p.b t := by nlinarith
  have hz := p.zeta_lt hρT hb hs hbs hgood hst ht hbt0
  have hH := p.H_nonneg hρT i t (by omega)
  have h1 := p.inner_x_y3 (s := s) t i
  have h2 : p.b t * μ ≤ p.b t * ⟪p.vstar, p.y i⟫ := mul_le_mul_of_nonneg_left (p.margin i) hbt0.le
  have hk := p.kap_pos hρT hb hs hbs
  have hal := (p.mem_Sc).1 hi
  have h3 : -(p.kap s * p.R s) ≤ p.pc s t * p.al s i := by
    have := mul_le_mul_of_nonneg_left hal.le hp.1.le
    have := mul_le_mul_of_nonneg_left hp.2 hk.le
    nlinarith
  have hRk := p.R_kap hρT hb hs hbs
  have h4 := p.neg_norm_le_inner_y (p.zeta s t) i
  have h5 : μ * ((1 - μ ^ 2 / 64) * p.b s) ≤ μ * p.b t := mul_le_mul_of_nonneg_left hbt hμ.le
  have h6 : μ * (63 / 64 * p.b s) ≤ μ * ((1 - μ ^ 2 / 64) * p.b s) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ hbpos.le) hμ.le
  unfold M
  rw [mul_comm (p.R s)] at hRk
  nlinarith

include hρT hb hs hbs ht1 hgood hρ1 in
/-- Step 6: the samples outside `S` carry weight at most `B⁻⁶`. -/
lemma sum_Sc_le {t : ℕ} (hst : s ≤ t) (ht : t < t1) (hp : 0 < p.pc s t ∧ p.pc s t ≤ p.R s) :
    ∑ i ∈ p.Sc s, p.om i t ≤ 1 / p.B ^ 6 := by
  have hB := p.B_pos
  calc ∑ i ∈ p.Sc s, p.om i t ≤ ∑ _i ∈ p.Sc s, p.B / p.B ^ 8 :=
        Finset.sum_le_sum fun i hi => p.om_le_of_M i t 8 (by
          push_cast; exact p.M_out hρT hb hs hbs ht1 hgood hρ1 hst ht hp hi)
    _ = (p.Sc s).card * (p.B / p.B ^ 8) := by simp
    _ ≤ m * (p.B / p.B ^ 8) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    _ ≤ p.B * (p.B / p.B ^ 8) := mul_le_mul_of_nonneg_right hb.B_ge_m (by positivity)
    _ = 1 / p.B ^ 6 := by field_simp

include hρT hb hs hbs ht1 hgood hρ1 in
/-- Step 6: the samples in `S` carry weight at least `c/2`. -/
lemma sum_S_ge {t : ℕ} (hst : s ≤ t) (ht : t < t1) (hp : 0 < p.pc s t ∧ p.pc s t ≤ p.R s) :
    cl / 2 ≤ ∑ i ∈ p.S s, p.om i t := by
  have h1 := p.sum_Sc_le hρT hb hs hbs ht1 hgood hρ1 hst ht hp
  have h2 := p.sum_S_add_Sc s (fun i => p.om i t)
  have h3 := p.c_ge' (t := t) (by omega)
  unfold c at h3
  linarith [hb.step6a]

include hρT hb hs hbs ht1 hgood hρ1 in
/-- Step 6, (A.8): `ν_t ≤ -κc/4`. -/
lemma nu_le {t : ℕ} (hst : s ≤ t) (ht : t < t1) (hp : 0 < p.pc s t ∧ p.pc s t ≤ p.R s) :
    p.nu s t ≤ -(p.kap s * cl / 4) := by
  have hk := p.kap_pos hρT hb hs hbs
  have hS := p.sum_S_ge hρT hb hs hbs ht1 hgood hρ1 hst ht hp
  have hSc := p.sum_Sc_le hρT hb hs hbs ht1 hgood hρ1 hst ht hp
  have hsplit := p.sum_S_add_Sc s (fun i => p.om i t * p.al s i)
  have h1 : ∑ i ∈ p.S s, p.om i t * p.al s i ≤ -(p.kap s * (cl / 2)) := by
    calc ∑ i ∈ p.S s, p.om i t * p.al s i ≤ ∑ i ∈ p.S s, p.om i t * (-p.kap s) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left ((p.mem_S).1 hi) (p.om_pos i t).le
      _ = -(p.kap s * ∑ i ∈ p.S s, p.om i t) := by rw [← Finset.sum_mul]; ring
      _ ≤ -(p.kap s * (cl / 2)) := by
          have := mul_le_mul_of_nonneg_left hS hk.le; linarith
  have h2 : ∑ i ∈ p.Sc s, p.om i t * p.al s i ≤ ∑ i ∈ p.Sc s, p.om i t :=
    Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (p.om_pos i t).le (p.al_le_one hρT hb hs hbs i)
  have h3 : ⟪p.e t, p.u s⟫ ≤ Eb / p.B ^ 6 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [p.u_norm hρT hb hs hbs, mul_one]
    exact p.e_le' (by omega)
  have h4 := p.kap_big hρT hb hs hbs
  have e : (Eb + 1) / p.B ^ 6 = Eb / p.B ^ 6 + 1 / p.B ^ 6 := by ring
  unfold nu
  linarith

include hρT hb hs hbs ht1 hgood hρ1 in
/-- Step 6: `0 < p_t ≤ R` on the window. -/
theorem pc_bounds : ∀ t, s ≤ t → t < t1 → 0 < p.pc s t ∧ p.pc s t ≤ p.R s := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base =>
    intro _
    rw [p.pc_s hρT hb hs hbs]
    exact ⟨p.R_pos hρT hb hs hbs, le_rfl⟩
  | succ t hst ih =>
    intro ht
    have ih := ih (by omega)
    have hν := p.nu_le hρT hb hs hbs ht1 hgood hρ1 hst (by omega) ih
    have hsucc := p.pc_succ s (t := t) (by omega)
    have hk := p.kap_pos hρT hb hs hbs
    have hcl := p.cl_pos
    have hρp : 0 ≤ p.ρ * p.pc s t := mul_nonneg p.rho_nonneg ih.1.le
    refine ⟨(hgood (t + 1) (by omega) ht).1, ?_⟩
    have : 0 < p.kap s * cl / 4 := by positivity
    have e : (1 - p.ρ) * p.pc s t = p.pc s t - p.ρ * p.pc s t := by ring
    linarith [ih.2]

include hρT hb hs hbs ht1 hgood hρ1 in
lemma nu_neg {t : ℕ} (hst : s ≤ t) (ht : t < t1) : p.nu s t < 0 := by
  have hp := p.pc_bounds hρT hb hs hbs ht1 hgood hρ1 t hst ht
  have hν := p.nu_le hρT hb hs hbs ht1 hgood hρ1 hst ht hp
  have hk := p.kap_pos hρT hb hs hbs
  have hcl := p.cl_pos
  have : 0 < p.kap s * cl / 4 := by positivity
  linarith

end step6

/-! ### Step 8 -/

include hρT hb hs hbs in
/-- Step 8: if the stopping rule fires at `σ < T` and `ρ(σ - s) ≤ δ_μ`, then
`b_σ ≥ (1 + μ²/16) b_s`. -/
theorem b_growth {σ : ℕ} (hsσ : s < σ) (hσT : σ < p.T)
    (hρσ : p.ρ * ((σ - s : ℕ) : ℝ) ≤ μ ^ 2 / 64) (hbad : ¬ p.Good s σ) :
    (1 + μ ^ 2 / 16) * p.b s ≤ p.b σ := by
  have hμ := p.mu_pos
  have hm := p.m_pos (by omega)
  have hμ1 := p.mu_le_one hm
  have hbpos := p.b_s_pos hbs
  have hμb := p.mu_b_s_ge hbs
  have hlog := p.one_le_log_B
  have hB := p.B_pos
  have h1ρ := p.one_sub_rho_nonneg hρT (by omega)
  have hun := p.unroll s (σ - s) (by omega)
  rw [show s + (σ - s) = σ by omega] at hun
  set k := σ - s with hk
  set β := (1 - p.ρ) ^ k with hβ
  set cf : ℕ → ℝ := fun j => (1 - p.ρ) ^ (k - 1 - j) with hcf
  have hcf0 : ∀ j, 0 ≤ cf j := fun j => pow_nonneg h1ρ _
  set Gv : E := ∑ j ∈ Finset.range k, cf j • ∑ i, p.om i (s + j) • p.y i with hGv
  set Ev : E := ∑ j ∈ Finset.range k, cf j • p.e (s + j) with hEv
  set W : ℝ := ∑ j ∈ Finset.range k, cf j * ∑ i, p.om i (s + j) with hW
  have hsplit : p.x σ = β • p.x s + Gv + Ev := by
    rw [hun, add_assoc]
    congr 1
    rw [hGv, hEv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [g, smul_add]
  -- `‖G‖ ≤ W`, `⟪G, v⋆⟫ ≥ μ W`, `‖E'‖ ≤ D B⁻⁵`
  have hGn : ‖Gv‖ ≤ W := by
    rw [hGv, hW]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcf0 j)]
    apply mul_le_mul_of_nonneg_left _ (hcf0 j)
    refine (norm_sum_le (Finset.univ : Finset (Fin m)) (fun i => p.om i (s + j) • p.y i)).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.om_pos i _).le]
    exact mul_le_of_le_one_right (p.om_pos i _).le (p.norm_y i)
  have hGvi : μ * W ≤ ⟪Gv, p.vstar⟫ := by
    rw [hGv, hW, sum_inner, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [real_inner_smul_left, sum_inner, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm p.vstar (p.y i)]
    have := mul_le_mul_of_nonneg_left (p.margin i) (p.om_pos i (s + j)).le
    have := mul_le_mul_of_nonneg_left this (hcf0 j)
    linarith
  have hW0 : 0 ≤ W := le_trans (norm_nonneg _) hGn
  have hEn : ‖Ev‖ ≤ D μ cl Q Eb / p.B ^ 5 := p.disc_err_le hb.hE hρT s k (by omega)
  have hE2 : 2 * ‖Ev‖ ≤ μ ^ 2 / 32 * p.b s := by
    have h8 := hb.step8
    have : μ / 2 ≤ μ ^ 2 / 32 * p.b s := by nlinarith
    have e : 4 * D μ cl Q Eb / p.B ^ 5 = 4 * (D μ cl Q Eb / p.B ^ 5) := by ring
    linarith
  -- `β ≥ 1 - δ_μ`
  have hβ1 : 1 - μ ^ 2 / 64 ≤ β := by
    have := p.one_sub_le_pow hρT (k := k) (by omega)
    rw [mul_comm] at hρσ
    linarith
  -- `b_σ ≥ β b_s + μ W - ‖E'‖`
  have hbσ : β * p.b s + μ * W - ‖Ev‖ ≤ p.b σ := by
    have h1 : p.b σ = β * p.b s + ⟪Gv, p.vstar⟫ + ⟪Ev, p.vstar⟫ := by
      rw [b, hsplit, inner_add_left, inner_add_left, real_inner_smul_left, b]
    have h2 : -‖Ev‖ ≤ ⟪Ev, p.vstar⟫ := by
      have := abs_real_inner_le_norm Ev p.vstar
      rw [p.norm_vstar, mul_one] at this
      linarith [neg_abs_le ⟪Ev, p.vstar⟫]
    linarith
  have hEv0 := norm_nonneg Ev
  have hμW : μ * W ≤ W := mul_le_of_le_one_left hW0 hμ1
  have hμE : μ * ‖Ev‖ ≤ ‖Ev‖ := mul_le_of_le_one_left hEv0 hμ1
  have hx2 : μ ^ 2 ≤ 1 := by nlinarith
  have hβb : (1 - μ ^ 2 / 64) * p.b s ≤ β * p.b s := mul_le_mul_of_nonneg_right hβ1 hbpos.le
  unfold Good at hbad
  rw [not_and_or] at hbad
  rcases hbad with hp | hz
  · -- `p_σ ≤ 0`: `W ≥ β R - ‖E'‖ ≥ β μ b_s/4 - ‖E'‖`
    push Not at hp
    have hR := p.R_gt hρT hb hs hbs
    have hpσ : p.pc s σ = β * p.R s + ⟪Gv, p.u s⟫ + ⟪Ev, p.u s⟫ := by
      rw [pc, hsplit, inner_add_left, inner_add_left, real_inner_smul_left, ← pc,
        p.pc_s hρT hb hs hbs]
    have hu1 := p.u_norm hρT hb hs hbs
    have hG1 : -W ≤ ⟪Gv, p.u s⟫ := by
      have := abs_real_inner_le_norm Gv (p.u s)
      rw [hu1, mul_one] at this
      linarith [neg_abs_le ⟪Gv, p.u s⟫]
    have hE1 : -‖Ev‖ ≤ ⟪Ev, p.u s⟫ := by
      have := abs_real_inner_le_norm Ev (p.u s)
      rw [hu1, mul_one] at this
      linarith [neg_abs_le ⟪Ev, p.u s⟫]
    have hβ0 : 0 ≤ β := by linarith
    have hWR : β * (μ * p.b s / 4) - ‖Ev‖ ≤ W := by
      have := mul_le_mul_of_nonneg_left hR.le hβ0
      linarith
    have h3 : μ * (β * (μ * p.b s / 4) - ‖Ev‖) ≤ μ * W := mul_le_mul_of_nonneg_left hWR hμ.le
    -- `b_σ ≥ β (1 + μ²/4) b_s - 2‖E'‖`
    have h4 : β * (1 + μ ^ 2 / 4) * p.b s - 2 * ‖Ev‖ ≤ p.b σ := by nlinarith
    have h5 : (1 - μ ^ 2 / 64) * (1 + μ ^ 2 / 4) * p.b s ≤ β * (1 + μ ^ 2 / 4) * p.b s := by
      have := mul_le_mul_of_nonneg_right hβb (by positivity : (0 : ℝ) ≤ 1 + μ ^ 2 / 4)
      linarith
    have h6 : (1 + μ ^ 2 / 16) * p.b s + μ ^ 2 / 32 * p.b s ≤
        (1 - μ ^ 2 / 64) * (1 + μ ^ 2 / 4) * p.b s := by
      have hx : 0 ≤ μ ^ 2 := sq_nonneg μ
      have : 0 ≤ (9 * μ ^ 2 / 64 - μ ^ 4 / 256) * p.b s := by
        apply mul_nonneg _ hbpos.le; nlinarith
      nlinarith
    linarith
  · -- `‖ζ_σ‖ ≥ μ b_σ/8`: `W ≥ μ b_σ/8 - ‖E'‖`
    push Not at hz
    have hu1 := p.u_norm hρT hb hs hbs
    have hzσ : p.zeta s σ = projU (p.u s) (projU p.vstar Gv) + projU (p.u s) (projU p.vstar Ev) := by
      rw [zeta, hsplit, map_add, map_add, map_add, map_add, map_smul, map_smul]
      have : projU (p.u s) (projU p.vstar (p.x s)) = 0 := p.zeta_s hρT hb hs hbs
      rw [this, smul_zero, zero_add]
    have hn : ‖p.zeta s σ‖ ≤ W + ‖Ev‖ := by
      rw [hzσ]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_projU_le hu1 _).trans ((norm_projU_le p.norm_vstar _).trans hGn)
      · exact (norm_projU_le hu1 _).trans (norm_projU_le p.norm_vstar _)
    have h3 : μ * (μ * p.b σ / 8 - ‖Ev‖) ≤ μ * W :=
      mul_le_mul_of_nonneg_left (by linarith) hμ.le
    -- `(1 - μ²/8) b_σ ≥ (1 - 3μ²/64) b_s`
    have h4 : (1 - μ ^ 2 / 8) * p.b σ ≥ (1 - μ ^ 2 / 64) * p.b s - μ ^ 2 / 32 * p.b s := by
      nlinarith
    by_contra hc
    push Not at hc
    have hpos : 0 < 1 - μ ^ 2 / 8 := by linarith
    have h5 := mul_lt_mul_of_pos_left hc hpos
    have h6 : (1 - μ ^ 2 / 8) * ((1 + μ ^ 2 / 16) * p.b s) ≤
        (1 - μ ^ 2 / 64) * p.b s - μ ^ 2 / 32 * p.b s := by
      have : 0 ≤ (μ ^ 2 / 64 + μ ^ 4 / 128) * p.b s := by positivity
      nlinarith
    linarith

end phase

end AuxProcess

end LogReg
