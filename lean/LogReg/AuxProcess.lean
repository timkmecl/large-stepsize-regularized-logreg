/-
Section 7, Lemma 11 (auxiliary estimate with shrinkage): the setting.

* `omg B M = B/(1+e^M)`, and the two facts (A.1) about it.
* `AuxProcess`: a process satisfying (A1)–(A3) on `[0, T]`. Condition (A4) mentions the
  constant `ε_*` of Lemma 11, so it is not part of the structure; the lemmas assume the
  parts of it they use (`ρ T ≤ 1/2`, and a bound on `ρ ln B`).
* The unrolled recursion (A.2) and the bounds `1/2 ≤ (1-ρ)^k ≤ 1` for `k ≤ T`.
* Step 2 of the proof: the coordinate along a direction `v` with `⟪v, y_i⟫ ≥ μ` grows,
  `T ≤ 1 + 4QB/(μc)`, and the (discounted) error sums are at most `D B⁻⁵`.

The lower bound `c` on the total weight is called `cl` (the paper's `\underline c`), and the
error constant `E` is called `Eb`.
-/
import LogReg.StableSet

open Real Set Finset
open scoped RealInnerProductSpace

namespace LogReg

/-! ### The weight function `ω(M) = B/(1+e^M)` and (A.1) -/

/-- `ω(M) = B/(1+e^M) = B s(M)`. -/
noncomputable def omg (B M : ℝ) : ℝ := B * sig M

lemma omg_pos {B : ℝ} (hB : 0 < B) (M : ℝ) : 0 < omg B M := mul_pos hB (sig_pos M)

lemma omg_anti {B : ℝ} (hB : 0 ≤ B) {M M' : ℝ} (h : M ≤ M') : omg B M' ≤ omg B M :=
  mul_le_mul_of_nonneg_left (sig_anti h) hB

lemma sig_add_le {M : ℝ} (hM : 0 ≤ M) (Δ : ℝ) : sig (M + Δ) ≤ 2 * exp (-Δ) * sig M := by
  unfold sig
  rw [show 2 * exp (-Δ) * (1 + exp M)⁻¹ = (2 * exp (-Δ)) / (1 + exp M) by ring,
    inv_eq_one_div, div_le_div_iff₀ (one_add_exp_pos _) (one_add_exp_pos _)]
  have h1 : exp (-Δ) * exp Δ = 1 := by rw [← exp_add]; simp
  have key : 2 * exp (-Δ) * (1 + exp M * exp Δ) = 2 * exp (-Δ) + 2 * exp M := by
    rw [mul_add, mul_one, show 2 * exp (-Δ) * (exp M * exp Δ) = 2 * exp M * (exp (-Δ) * exp Δ)
      by ring, h1, mul_one]
  rw [exp_add, key]
  have := one_le_exp hM
  have := exp_pos (-Δ)
  linarith

/-- (A.1), first part: `ω(M+Δ) ≤ 2e^{-Δ} ω(M)` for `M ≥ 0`. -/
lemma omg_add_le {B : ℝ} (hB : 0 ≤ B) {M : ℝ} (hM : 0 ≤ M) (Δ : ℝ) :
    omg B (M + Δ) ≤ 2 * exp (-Δ) * omg B M := by
  unfold omg
  calc B * sig (M + Δ) ≤ B * (2 * exp (-Δ) * sig M) :=
        mul_le_mul_of_nonneg_left (sig_add_le hM Δ) hB
    _ = 2 * exp (-Δ) * (B * sig M) := by ring

/-- (A.1), second part (this is (F3)): `ω(βM) ≤ B^{1-β} ω(M)^β` for `0 ≤ β ≤ 1`. -/
lemma omg_mul_le {B : ℝ} (hB : 0 < B) (M : ℝ) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    omg B (β * M) ≤ B ^ (1 - β) * omg B M ^ β := by
  unfold omg
  have hs : sig (β * M) ≤ sig M ^ β := by
    have := sig_shrink_le M (ρ := 1 - β) (by linarith) (by linarith)
    simpa using this
  rw [mul_rpow hB.le (sig_pos M).le, ← mul_assoc, ← rpow_add hB,
    show 1 - β + β = 1 by ring, rpow_one]
  exact mul_le_mul_of_nonneg_left hs hB.le

/-! ### The process -/

/-- A process satisfying (A1)–(A3) of Section 7 on `[0, T]`, with constants
`μ, c (= cl), Q, E (= Eb)`. The margins are `M_{i,t} = H_{i,t} + ⟪x_t, y_i⟫` and the weights
`ω_{i,t} = B/(1+e^{M_{i,t}})`. -/
structure AuxProcess (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (μ cl Q Eb : ℝ) where
  y : Fin m → E
  vstar : E
  B : ℝ
  ρ : ℝ
  T : ℕ
  H : Fin m → ℕ → ℝ
  x : ℕ → E
  e : ℕ → E
  mu_pos : 0 < μ
  cl_pos : 0 < cl
  Q_pos : 0 < Q
  Eb_nonneg : 0 ≤ Eb
  B_ge : exp 1 ≤ B
  rho_nonneg : 0 ≤ ρ
  norm_y : ∀ i, ‖y i‖ ≤ 1
  norm_vstar : ‖vstar‖ = 1
  margin : ∀ i, μ ≤ ⟪vstar, y i⟫
  /-- (A1) -/
  H_zero : ∀ i, 0 ≤ H i 0
  H_step : ∀ i, ∀ t < T, (1 - ρ) * H i t ≤ H i (t + 1)
  /-- (A2) -/
  x_zero : x 0 = 0
  x_step : ∀ t < T,
    x (t + 1) = (1 - ρ) • x t + (∑ i, omg B (H i t + ⟪x t, y i⟫) • y i + e t)
  /-- (A3) -/
  om_lt : ∀ i, ∀ t < T, omg B (H i t + ⟪x t, y i⟫) < B / 4
  c_ge : ∀ t < T, cl ≤ ∑ i, omg B (H i t + ⟪x t, y i⟫)
  x_le : ∀ t < T, ‖x t‖ ≤ Q * B
  e_le : ∀ t < T, ‖e t‖ ≤ Eb / B ^ 6

namespace AuxProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {μ cl Q Eb : ℝ} (p : AuxProcess E m μ cl Q Eb)

/-- The margin `M_{i,t} = H_{i,t} + ⟪x_t, y_i⟫`. -/
def M (i : Fin m) (t : ℕ) : ℝ := p.H i t + ⟪p.x t, p.y i⟫

/-- The weight `ω_{i,t}`. -/
noncomputable def om (i : Fin m) (t : ℕ) : ℝ := omg p.B (p.M i t)

/-- The total weight `c_t = Σ_i ω_{i,t}`. -/
noncomputable def c (t : ℕ) : ℝ := ∑ i, p.om i t

/-- The increment `g_t = Σ_i ω_{i,t} y_i + e_t`, so that `x_{t+1} = (1-ρ) x_t + g_t`. -/
noncomputable def g (t : ℕ) : E := ∑ i, p.om i t • p.y i + p.e t

/-! #### Basic facts -/

lemma B_pos : 0 < p.B := lt_of_lt_of_le (exp_pos 1) p.B_ge

lemma one_le_B : 1 ≤ p.B := le_trans (one_le_exp zero_le_one) p.B_ge

lemma one_le_log_B : 1 ≤ log p.B := by
  rw [le_log_iff_exp_le p.B_pos]; exact p.B_ge

lemma om_pos (i : Fin m) (t : ℕ) : 0 < p.om i t := omg_pos p.B_pos _

lemma c_nonneg (t : ℕ) : 0 ≤ p.c t :=
  Finset.sum_nonneg fun i _ => (p.om_pos i t).le

lemma om_le_c (i : Fin m) (t : ℕ) : p.om i t ≤ p.c t :=
  Finset.single_le_sum (f := fun j => p.om j t) (fun j _ => (p.om_pos j t).le)
    (Finset.mem_univ i)

lemma x_succ {t : ℕ} (ht : t < p.T) : p.x (t + 1) = (1 - p.ρ) • p.x t + p.g t :=
  p.x_step t ht

lemma om_lt' (i : Fin m) {t : ℕ} (ht : t < p.T) : p.om i t < p.B / 4 := p.om_lt i t ht

lemma c_ge' {t : ℕ} (ht : t < p.T) : cl ≤ p.c t := p.c_ge t ht

lemma c_pos {t : ℕ} (ht : t < p.T) : 0 < p.c t := lt_of_lt_of_le p.cl_pos (p.c_ge' ht)

lemma e_le' {t : ℕ} (ht : t < p.T) : ‖p.e t‖ ≤ Eb / p.B ^ 6 := p.e_le t ht

/-- A process with `T ≥ 1` has at least one sample. -/
lemma m_pos (hT : 1 ≤ p.T) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have := p.c_ge' (t := 0) (by omega)
    simp [c] at this
    linarith [p.cl_pos]
  · exact h

/-- `ω_{i,t} < B/4` gives `M_{i,t} > 0` (indeed `> ln 3`). -/
lemma M_pos (i : Fin m) {t : ℕ} (ht : t < p.T) : 0 < p.M i t := by
  apply pos_of_sig_lt_half
  have h := p.om_lt' i ht
  unfold om omg at h
  have hB := p.B_pos
  have : sig (p.M i t) < 1 / 4 := by
    by_contra hc
    push Not at hc
    nlinarith
  linarith

/-- `c < m B / 4`, so in particular `cl < m B`. -/
lemma c_lt {t : ℕ} (ht : t < p.T) : p.c t < m * p.B / 4 := by
  have hm := p.m_pos (by omega)
  calc p.c t = ∑ i, p.om i t := rfl
    _ < ∑ _i : Fin m, p.B / 4 :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩)
          (fun i _ => p.om_lt' i ht)
    _ = m * p.B / 4 := by simp; ring

/-! #### Consequences of `ρ T ≤ 1/2` (from (A4)) -/

section rhoT

variable (hρT : p.ρ * p.T ≤ 1 / 2)
include hρT

lemma rho_le_half (hT : 1 ≤ p.T) : p.ρ ≤ 1 / 2 := by
  have : p.ρ * 1 ≤ p.ρ * p.T :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hT) p.rho_nonneg
  linarith

lemma rho_mul_le {k : ℕ} (hk : k ≤ p.T) : p.ρ * k ≤ 1 / 2 :=
  le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) p.rho_nonneg) hρT

/-- `1 - ρ ≥ 0` (trivial if `T = 0`; we only use it then for `t < T`). -/
lemma one_sub_rho_nonneg (hT : 1 ≤ p.T) : 0 ≤ 1 - p.ρ := by
  linarith [p.rho_le_half hρT hT]

/-- `1 - kρ ≤ (1-ρ)^k` for `k ≤ T` (Bernoulli). -/
lemma one_sub_le_pow {k : ℕ} (hk : k ≤ p.T) : 1 - k * p.ρ ≤ (1 - p.ρ) ^ k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  have hρ := p.rho_le_half hρT (by omega)
  have := one_add_mul_le_pow (a := -p.ρ) (by linarith [p.rho_nonneg]) k
  rw [← sub_eq_add_neg] at this
  linarith

/-- Every factor `(1-ρ)^k` with `k ≤ T` lies in `[1/2, 1]`. -/
lemma pow_mem {k : ℕ} (hk : k ≤ p.T) : 1 / 2 ≤ (1 - p.ρ) ^ k ∧ (1 - p.ρ) ^ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; norm_num
  have hρ := p.rho_le_half hρT (by omega)
  refine ⟨?_, pow_le_one₀ (by linarith) (by linarith [p.rho_nonneg])⟩
  have h1 := p.one_sub_le_pow hρT hk
  have h2 := p.rho_mul_le hρT hk
  linarith

/-- (A1) gives `H_{i,t} ≥ 0` for `t ≤ T`. -/
lemma H_nonneg (i : Fin m) : ∀ t ≤ p.T, 0 ≤ p.H i t := by
  intro t ht
  induction t with
  | zero => exact p.H_zero i
  | succ t ih =>
    have h1 := p.one_sub_rho_nonneg hρT (by omega)
    have := p.H_step i t (by omega)
    have := mul_nonneg h1 (ih (by omega))
    linarith

end rhoT

/-! #### The unrolled recursion (A.2) -/

/-- (A.2): `x_{s+k} = (1-ρ)^k x_s + Σ_{j<k} (1-ρ)^{k-1-j} g_{s+j}` for `s + k ≤ T`. -/
theorem unroll (s : ℕ) : ∀ k, s + k ≤ p.T →
    p.x (s + k) = (1 - p.ρ) ^ k • p.x s +
      ∑ j ∈ Finset.range k, (1 - p.ρ) ^ (k - 1 - j) • p.g (s + j) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hlt : s + k < p.T := by omega
    rw [show s + (k + 1) = s + k + 1 by ring, p.x_succ hlt, ih (by omega),
      Finset.sum_range_succ, smul_add, smul_smul, Finset.smul_sum, ← pow_succ',
      show k + 1 - 1 - k = 0 by omega, pow_zero, one_smul, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [smul_smul, ← pow_succ']
    congr 2
    omega

/-- The error constant `D = E (1 + 4Q/(μc))`. -/
noncomputable def D (μ cl Q Eb : ℝ) : ℝ := Eb * (1 + 4 * Q / (μ * cl))

lemma D_nonneg (q : AuxProcess E m μ cl Q Eb) : 0 ≤ D μ cl Q Eb := by
  have := q.Eb_nonneg; have := q.Q_pos; have := q.mu_pos; have := q.cl_pos
  unfold D; positivity

/-! #### Step 2: the coordinate along a good direction -/

section step2

variable (hE : Eb / p.B ^ 6 ≤ μ * cl / 2)
include hE

/-- `⟪g_t, v⟫ ≥ (μ/2) c_t` for `‖v‖ ≤ 1` with `⟪v, y_i⟫ ≥ μ`. -/
lemma inner_g_ge {v : E} (hv : ‖v‖ ≤ 1) (hvy : ∀ i, μ ≤ ⟪v, p.y i⟫) {t : ℕ} (ht : t < p.T) :
    μ / 2 * p.c t ≤ ⟪p.g t, v⟫ := by
  have hsum : μ * p.c t ≤ ⟪∑ i, p.om i t • p.y i, v⟫ := by
    rw [sum_inner, c, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm]
    have := hvy i
    have := p.om_pos i t
    nlinarith
  have he : -(μ * cl / 2) ≤ ⟪p.e t, v⟫ := by
    have h1 := abs_real_inner_le_norm (p.e t) v
    have h2 : ‖p.e t‖ * ‖v‖ ≤ ‖p.e t‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hv
    have h3 := p.e_le' ht
    have := neg_abs_le ⟪p.e t, v⟫
    linarith
  have hc := p.c_ge' ht
  have hμ := p.mu_pos
  have : μ * cl ≤ μ * p.c t := mul_le_mul_of_nonneg_left hc hμ.le
  rw [g, inner_add_left]
  linarith

/-- (A.3)/(eq:agrowth): `b_{t+1} ≥ (1-ρ) b_t + (μ/2) c_t`, with `b_t = ⟪x_t, v⟫`. -/
lemma coord_step {v : E} (hv : ‖v‖ ≤ 1) (hvy : ∀ i, μ ≤ ⟪v, p.y i⟫) {t : ℕ} (ht : t < p.T) :
    (1 - p.ρ) * ⟪p.x t, v⟫ + μ / 2 * p.c t ≤ ⟪p.x (t + 1), v⟫ := by
  rw [p.x_succ ht, inner_add_left, real_inner_smul_left]
  linarith [p.inner_g_ge hE hv hvy ht]

/-- `b_{t+1} ≥ (1-ρ) b_t`. -/
lemma coord_step' {v : E} (hv : ‖v‖ ≤ 1) (hvy : ∀ i, μ ≤ ⟪v, p.y i⟫) {t : ℕ} (ht : t < p.T) :
    (1 - p.ρ) * ⟪p.x t, v⟫ ≤ ⟪p.x (t + 1), v⟫ := by
  have := p.coord_step hE hv hvy ht
  have := mul_nonneg (div_nonneg p.mu_pos.le (by norm_num : (0 : ℝ) ≤ 2)) (p.c_nonneg t)
  linarith

variable (hρT : p.ρ * p.T ≤ 1 / 2)
include hρT

/-- `b_t ≥ μ c t / 4` for `t ≤ T`. -/
lemma coord_lower {v : E} (hv : ‖v‖ ≤ 1) (hvy : ∀ i, μ ≤ ⟪v, p.y i⟫) :
    ∀ t ≤ p.T, μ * cl / 4 * t ≤ ⟪p.x t, v⟫ := by
  intro t ht
  induction t with
  | zero => simp [p.x_zero]
  | succ t ih =>
    have hlt : t < p.T := by omega
    have ih := ih (by omega)
    have h1 := p.one_sub_rho_nonneg hρT (by omega)
    have hst := p.coord_step hE hv hvy hlt
    have hK : 0 < μ * cl / 4 := by have := p.mu_pos; have := p.cl_pos; positivity
    have hρt : p.ρ * t ≤ 1 / 2 := p.rho_mul_le hρT hlt.le
    have h2 : (1 - p.ρ) * (μ * cl / 4 * t) ≤ (1 - p.ρ) * ⟪p.x t, v⟫ :=
      mul_le_mul_of_nonneg_left ih h1
    have h3 : μ / 2 * cl ≤ μ / 2 * p.c t :=
      mul_le_mul_of_nonneg_left (p.c_ge' hlt) (by linarith [p.mu_pos])
    have h4 : μ * cl / 4 * (p.ρ * t) ≤ μ * cl / 4 * (1 / 2) :=
      mul_le_mul_of_nonneg_left hρt hK.le
    have e : (1 - p.ρ) * (μ * cl / 4 * t) + μ / 2 * cl =
        μ * cl / 4 * ((t : ℝ) + 1) + μ * cl / 4 - μ * cl / 4 * (p.ρ * t) := by ring
    push_cast
    linarith

/-- Step 2: `T ≤ 1 + 4QB/(μc)`. -/
theorem T_le : (p.T : ℝ) ≤ 1 + 4 * Q * p.B / (μ * cl) := by
  rcases Nat.eq_zero_or_pos p.T with h | h
  · rw [h]; have := p.Q_pos; have := p.B_pos; have := p.mu_pos; have := p.cl_pos
    push_cast; have : 0 ≤ 4 * Q * p.B / (μ * cl) := by positivity
    linarith
  have hlt : p.T - 1 < p.T := by omega
  have h1 := p.coord_lower hE hρT p.norm_vstar.le p.margin (p.T - 1) hlt.le
  have h2 : ⟪p.x (p.T - 1), p.vstar⟫ ≤ Q * p.B := by
    calc ⟪p.x (p.T - 1), p.vstar⟫ ≤ ‖p.x (p.T - 1)‖ * ‖p.vstar‖ := real_inner_le_norm _ _
      _ = ‖p.x (p.T - 1)‖ := by rw [p.norm_vstar, mul_one]
      _ ≤ Q * p.B := p.x_le _ hlt
  have hK : 0 < μ * cl := mul_pos p.mu_pos p.cl_pos
  have hcast : ((p.T - 1 : ℕ) : ℝ) = p.T - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at h1
  have h3 : ((p.T : ℝ) - 1) ≤ 4 * Q * p.B / (μ * cl) := by
    rw [le_div_iff₀ hK]; linarith
  linarith

/-- Step 2: `Σ_{t<T} ‖e_t‖ ≤ D B⁻⁵`. -/
theorem err_sum : ∑ t ∈ Finset.range p.T, ‖p.e t‖ ≤ D μ cl Q Eb / p.B ^ 5 := by
  have hB := p.B_pos
  have hB1 := p.one_le_B
  have hEb := p.Eb_nonneg
  have hK : 0 < μ * cl := mul_pos p.mu_pos p.cl_pos
  have h1 : ∑ t ∈ Finset.range p.T, ‖p.e t‖ ≤ p.T * (Eb / p.B ^ 6) := by
    calc ∑ t ∈ Finset.range p.T, ‖p.e t‖ ≤ ∑ _t ∈ Finset.range p.T, Eb / p.B ^ 6 :=
          Finset.sum_le_sum fun t ht => p.e_le' (Finset.mem_range.1 ht)
      _ = p.T * (Eb / p.B ^ 6) := by simp
  have h2 : (p.T : ℝ) * (Eb / p.B ^ 6) ≤ (1 + 4 * Q * p.B / (μ * cl)) * (Eb / p.B ^ 6) :=
    mul_le_mul_of_nonneg_right (p.T_le hE hρT) (by positivity)
  have h3 : (1 + 4 * Q * p.B / (μ * cl)) * (Eb / p.B ^ 6) =
      Eb / p.B ^ 6 + 4 * Q * Eb / (μ * cl) / p.B ^ 5 := by
    field_simp
  have h4 : Eb / p.B ^ 6 ≤ Eb / p.B ^ 5 := by
    apply div_le_div_of_nonneg_left hEb (by positivity)
    calc p.B ^ 5 = p.B ^ 5 * 1 := (mul_one _).symm
      _ ≤ p.B ^ 5 * p.B := mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = p.B ^ 6 := by ring
  have h5 : D μ cl Q Eb / p.B ^ 5 = Eb / p.B ^ 5 + 4 * Q * Eb / (μ * cl) / p.B ^ 5 := by
    unfold D; field_simp
  linarith

/-- Step 2: the discounted error sums in (A.2) are at most `D B⁻⁵` as well. -/
theorem disc_err_le (s k : ℕ) (hk : s + k ≤ p.T) :
    ‖∑ j ∈ Finset.range k, (1 - p.ρ) ^ (k - 1 - j) • p.e (s + j)‖ ≤ D μ cl Q Eb / p.B ^ 5 := by
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (p.err_sum hE hρT))
  have hsub : ∑ j ∈ Finset.range k, ‖p.e (s + j)‖ ≤ ∑ t ∈ Finset.range p.T, ‖p.e t‖ := by
    have hre := Finset.sum_Ico_eq_sum_range (fun t => ‖p.e t‖) s (s + k)
    rw [show s + k - s = k by omega] at hre
    rw [← hre]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro t ht
    simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
    omega
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) hsub
  rw [Finset.mem_range] at hj
  rw [norm_smul, Real.norm_eq_abs]
  have hpow := p.pow_mem hρT (k := k - 1 - j) (by omega)
  rw [abs_of_nonneg (by linarith [hpow.1])]
  exact mul_le_of_le_one_left (norm_nonneg _) hpow.2

/-- Step 2: `b_t ≥ (1-ρ)^{t-s} b_s` (written with `t = s + k`). -/
theorem coord_mono {v : E} (hv : ‖v‖ ≤ 1) (hvy : ∀ i, μ ≤ ⟪v, p.y i⟫) (s : ℕ) :
    ∀ k, s + k ≤ p.T → (1 - p.ρ) ^ k * ⟪p.x s, v⟫ ≤ ⟪p.x (s + k), v⟫ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hlt : s + k < p.T := by omega
    have h1 := p.one_sub_rho_nonneg hρT (by omega)
    have := p.coord_step' hE hv hvy hlt
    have := mul_le_mul_of_nonneg_left (ih (by omega)) h1
    rw [show s + (k + 1) = s + k + 1 by ring, pow_succ']
    linarith

/-- Step 2: once `b_t ≥ A_μ ln B` with `A_μ = 16/μ`, this persists, provided
`ρ ln B ≤ μ² c/64`. -/
theorem coord_stays {v : E} (hv : ‖v‖ ≤ 1) (hvy : ∀ i, μ ≤ ⟪v, p.y i⟫)
    (hρlog : p.ρ * log p.B ≤ μ ^ 2 * cl / 64) {t : ℕ} (ht : t < p.T)
    (hb : 16 / μ * log p.B ≤ ⟪p.x t, v⟫) :
    16 / μ * log p.B ≤ ⟪p.x (t + 1), v⟫ := by
  have hμ := p.mu_pos
  have hcl := p.cl_pos
  have hρ := p.rho_le_half hρT (by omega)
  have hρ0 := p.rho_nonneg
  have hst := p.coord_step hE hv hvy ht
  have hc : μ / 2 * cl ≤ μ / 2 * p.c t :=
    mul_le_mul_of_nonneg_left (p.c_ge' ht) (by linarith)
  by_cases hcase : p.ρ * ⟪p.x t, v⟫ ≤ μ * cl / 2
  · -- `b` does not decrease
    have e : (1 - p.ρ) * ⟪p.x t, v⟫ = ⟪p.x t, v⟫ - p.ρ * ⟪p.x t, v⟫ := by ring
    linarith
  · push Not at hcase
    -- `ρ b_t/2 > μc/4 ≥ ρ A_μ ln B`, so `b_t/2 > A_μ ln B`
    have hρpos : 0 < p.ρ := by
      rcases hρ0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hcase; simp at hcase; nlinarith
    have hA : p.ρ * (16 / μ * log p.B) ≤ μ * cl / 4 := by
      have e : p.ρ * (16 / μ * log p.B) = 16 / μ * (p.ρ * log p.B) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hρlog (by positivity : (0 : ℝ) ≤ 16 / μ)
      have e2 : 16 / μ * (μ ^ 2 * cl / 64) = μ * cl / 4 := by field_simp; ring
      linarith
    have hlt : p.ρ * (16 / μ * log p.B) < p.ρ * (⟪p.x t, v⟫ / 2) := by linarith
    have h2 : 16 / μ * log p.B < ⟪p.x t, v⟫ / 2 := lt_of_mul_lt_mul_left hlt hρ0
    have h3 : ⟪p.x t, v⟫ / 2 ≤ (1 - p.ρ) * ⟪p.x t, v⟫ := by
      have : 0 ≤ ⟪p.x t, v⟫ := by
        have := mul_pos hcl hμ
        nlinarith
      nlinarith
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ μ / 2) (p.c_nonneg t)
    linarith

end step2

end AuxProcess

end LogReg
