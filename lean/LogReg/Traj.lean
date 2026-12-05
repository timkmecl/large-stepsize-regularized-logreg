/-
Section 7: facts about a GD trajectory in the weight form (6) of the paper.

`Traj E n` bundles data `z`, a separator `e₁`, the margin `γ`, the stepsize `η`, the
regularization `λ` and a GD trajectory `w`. With `B = η/n`, `ρ = ηλ`,
`ω_{i,t} = B s(⟪z_i, w_t⟫)` and `P_t = Σ_i ω_{i,t}`:

* `w_succ`: `w_{t+1} = (1-ρ) w_t + Σ_i ω_{i,t} z_i`, and `P_t = P(w_t)`;
* `a_step`, `a_iter`: (Agrowth) for `a_t = ⟪w_t, e₁⟫`;
* `w_decomp`: `w_t = E_t + Σ_i A_i(t) z_i` with `E_t = (1-ρ)^t w_0`, `A_i(t) ≥ 0`;
* `m_telescope`, `norm_telescope`: the margin and norm changes along a stretch of steps;
* Step 1 of the proof of Lemma 12 (`norm_w_le`, `sumA_ge`): under (P3),
  `‖w_t‖ ≤ 9a_t/(8γ)` (the paper's `1.13 a_t/γ`) and `Σ_i A_i(t) ≥ a_t - ‖E_t‖`.
-/
import LogReg.AuxLemma11
import LogReg.Numerics

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

/-- A GD trajectory on separable data. -/
structure Traj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) where
  z : Fin n → E
  e₁ : E
  γ : ℝ
  η : ℝ
  lam : ℝ
  w : ℕ → E
  sep : Separable z γ e₁
  step : ∀ t, w (t + 1) = gdStep z η lam (w t)
  lam_nonneg : 0 ≤ lam
  eta_pos : 0 < η

namespace Traj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (g : Traj E n)

/-- `B = η/n`. -/
noncomputable def B : ℝ := g.η / n

/-- `ρ = ηλ`. -/
def ρ : ℝ := g.η * g.lam

/-- The margin `m_{i,t} = ⟪z_i, w_t⟫`. -/
def m (i : Fin n) (t : ℕ) : ℝ := ⟪g.z i, g.w t⟫

/-- The weight `ω_{i,t} = B s(m_{i,t})`. -/
noncomputable def om (i : Fin n) (t : ℕ) : ℝ := omg g.B (g.m i t)

/-- The total weight `P_t = Σ_i ω_{i,t} = P(w_t)`. -/
noncomputable def Pt (t : ℕ) : ℝ := ∑ i, g.om i t

/-- The separator coordinate `a_t = ⟪w_t, e₁⟫`. -/
def a (t : ℕ) : ℝ := ⟪g.w t, g.e₁⟫

/-- `E_t = (1-ρ)^t w_0`. -/
noncomputable def Et (t : ℕ) : E := (1 - g.ρ) ^ t • g.w 0

/-- `A_i(t) = Σ_{j<t} (1-ρ)^{t-1-j} ω_{i,j}`. -/
noncomputable def Ac (i : Fin n) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, (1 - g.ρ) ^ (t - 1 - j) * g.om i j

/-- The span `V = span{z_i}` and the rank `r`. -/
abbrev V : Submodule ℝ E := Submodule.span ℝ (Set.range g.z)

noncomputable abbrev r : ℕ := finrank ℝ g.V

lemma n_pos (q : Traj E n) : 0 < n := q.sep.n_pos

lemma n_pos' (q : Traj E n) : (0 : ℝ) < n := by exact_mod_cast q.n_pos

lemma B_pos : 0 < g.B := div_pos g.eta_pos g.n_pos'

lemma rho_nonneg : 0 ≤ g.ρ := mul_nonneg g.eta_pos.le g.lam_nonneg

lemma gamma_pos : 0 < g.γ := g.sep.gamma_pos

lemma gamma_le_one : g.γ ≤ 1 := g.sep.gamma_le_one

lemma om_pos (i : Fin n) (t : ℕ) : 0 < g.om i t := omg_pos g.B_pos _

lemma Pt_nonneg (t : ℕ) : 0 ≤ g.Pt t := Finset.sum_nonneg fun i _ => (g.om_pos i t).le

lemma om_le_Pt (i : Fin n) (t : ℕ) : g.om i t ≤ g.Pt t :=
  Finset.single_le_sum (f := fun j => g.om j t) (fun j _ => (g.om_pos j t).le)
    (Finset.mem_univ i)

lemma Pt_eq (t : ℕ) : P g.z g.η (g.w t) = g.Pt t := by
  rw [P_eq_sum, Finset.mul_sum]; rfl

lemma eta_eq : g.η = n * g.B := by
  have := g.n_pos'
  unfold B; field_simp

lemma z_mem_V (i : Fin n) : g.z i ∈ g.V := Submodule.subset_span (Set.mem_range_self i)

lemma abs_m_le (i : Fin n) (t : ℕ) : |g.m i t| ≤ ‖g.w t‖ :=
  abs_inner_z_le g.sep.norm_le i _

lemma a_le_norm (t : ℕ) : g.a t ≤ ‖g.w t‖ := by
  have := real_inner_le_norm (g.w t) g.e₁
  rwa [g.sep.e₁_norm, mul_one] at this

/-- The step in weight form: `w_{t+1} = (1-ρ) w_t + Σ_i ω_{i,t} z_i`. -/
lemma w_succ (t : ℕ) : g.w (t + 1) = (1 - g.ρ) • g.w t + ∑ i, g.om i t • g.z i := by
  rw [g.step, gdStep_eq]
  unfold v
  rw [Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; rfl

/-- (Agrowth): `a_{t+1} ≥ (1-ρ) a_t + γ P_t`. -/
lemma a_step (t : ℕ) : (1 - g.ρ) * g.a t + g.γ * g.Pt t ≤ g.a (t + 1) := by
  have h := inner_v_e₁ g.sep.sep g.eta_pos.le (g.w t)
  rw [g.Pt_eq] at h
  unfold a ρ
  rw [g.step, gdStep_eq, inner_add_left, real_inner_smul_left]
  linarith

/-- Margins after one step. -/
lemma m_succ (i : Fin n) (t : ℕ) :
    g.m i (t + 1) = (1 - g.ρ) * g.m i t + ∑ j, g.om j t * ⟪g.z i, g.z j⟫ := by
  unfold m
  rw [g.w_succ, inner_add_right, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right]

section rho

variable (hρ1 : g.ρ ≤ 1)
include hρ1

lemma one_sub_rho_nonneg : 0 ≤ 1 - g.ρ := by linarith

omit hρ1 in
/-- A margin drops by at most `ρ ‖w_t‖ + P_t` per step. -/
lemma m_drop (i : Fin n) (t : ℕ) : g.m i t - g.m i (t + 1) ≤ g.ρ * ‖g.w t‖ + g.Pt t := by
  rw [g.m_succ]
  have h1 : -(∑ j, g.om j t * ⟪g.z i, g.z j⟫) ≤ g.Pt t := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := abs_inner_z_le g.sep.norm_le i (g.z j)
    have := g.sep.norm_le j
    have := g.om_pos j t
    have h2 : -⟪g.z i, g.z j⟫ ≤ 1 := by linarith [neg_abs_le ⟪g.z i, g.z j⟫]
    nlinarith
  have h2 : g.ρ * g.m i t ≤ g.ρ * ‖g.w t‖ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (g.abs_m_le i t)) g.rho_nonneg
  linarith

/-- `‖w_{t+1}‖ ≤ ‖w_t‖ + P_t`. -/
lemma norm_succ_le (t : ℕ) : ‖g.w (t + 1)‖ ≤ ‖g.w t‖ + g.Pt t := by
  rw [g.w_succ]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (g.one_sub_rho_nonneg hρ1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [g.rho_nonneg])
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (g.om_pos i t)]
    exact mul_le_of_le_one_right (g.om_pos i t).le (g.sep.norm_le i)

omit hρ1 in
/-- Telescoping the margin: `m_{i,s} - m_{i,s+k} ≤ Σ_{j<k} (ρ ‖w_{s+j}‖ + P_{s+j})`. -/
lemma m_telescope (i : Fin n) (s : ℕ) : ∀ k, g.m i s - g.m i (s + k) ≤
    ∑ j ∈ Finset.range k, (g.ρ * ‖g.w (s + j)‖ + g.Pt (s + j)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show s + (k + 1) = s + k + 1 by ring]
    have := g.m_drop i (s + k)
    linarith

/-- `‖w_{s+k}‖ ≤ ‖w_s‖ + Σ_{j<k} P_{s+j}`. -/
lemma norm_telescope (s : ℕ) : ∀ k, ‖g.w (s + k)‖ ≤ ‖g.w s‖ + ∑ j ∈ Finset.range k, g.Pt (s + j) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show s + (k + 1) = s + k + 1 by ring]
    have := g.norm_succ_le hρ1 (s + k)
    linarith

/-- Iterating (Agrowth): `a_{s+k} ≥ (1-ρ)^k (a_s + γ Σ_{j<k} P_{s+j})`. -/
lemma a_iter (s : ℕ) : ∀ k, (1 - g.ρ) ^ k * (g.a s + g.γ * ∑ j ∈ Finset.range k, g.Pt (s + j)) ≤
    g.a (s + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := g.one_sub_rho_nonneg hρ1
    have hpow : (1 - g.ρ) ^ (k + 1) ≤ 1 := pow_le_one₀ h1 (by linarith [g.rho_nonneg])
    have hγP : 0 ≤ g.γ * g.Pt (s + k) := mul_nonneg g.gamma_pos.le (g.Pt_nonneg _)
    have hst := g.a_step (s + k)
    have h2 := mul_le_mul_of_nonneg_left ih h1
    have h3 : (1 - g.ρ) ^ (k + 1) * (g.γ * g.Pt (s + k)) ≤ g.γ * g.Pt (s + k) :=
      mul_le_of_le_one_left hγP hpow
    rw [Finset.sum_range_succ, show s + (k + 1) = s + k + 1 by ring, pow_succ']
    have e : (1 - g.ρ) * (1 - g.ρ) ^ k * (g.a s + g.γ *
        (∑ j ∈ Finset.range k, g.Pt (s + j) + g.Pt (s + k))) =
        (1 - g.ρ) * ((1 - g.ρ) ^ k * (g.a s + g.γ * ∑ j ∈ Finset.range k, g.Pt (s + j))) +
        (1 - g.ρ) ^ (k + 1) * (g.γ * g.Pt (s + k)) := by ring
    rw [e]
    linarith

/-- Bernoulli: `1 - kρ ≤ (1-ρ)^k`. -/
lemma one_sub_le_pow (k : ℕ) : 1 - k * g.ρ ≤ (1 - g.ρ) ^ k := by
  have := one_add_mul_le_pow (a := -g.ρ) (by linarith [g.rho_nonneg]) k
  rw [← sub_eq_add_neg] at this
  linarith

lemma Ac_nonneg (i : Fin n) (t : ℕ) : 0 ≤ g.Ac i t :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (pow_nonneg (g.one_sub_rho_nonneg hρ1) _) (g.om_pos i j).le

end rho

/-- `w_t = E_t + Σ_i A_i(t) z_i`. -/
lemma w_decomp : ∀ t, g.w t = g.Et t + ∑ i, g.Ac i t • g.z i := by
  intro t
  induction t with
  | zero => simp [Et, Ac]
  | succ t ih =>
    rw [g.w_succ, ih, smul_add, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
    unfold Et
    rw [smul_smul, ← pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    unfold Ac
    rw [Finset.sum_range_succ, show t + 1 - 1 - t = 0 by omega, pow_zero, one_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← mul_assoc, ← pow_succ']
    congr 2
    omega

lemma w_mem_V (h0 : g.w 0 ∈ g.V) : ∀ t, g.w t ∈ g.V := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [g.w_succ]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (g.z_mem_V i))

/-! ### Step 1 of the proof of Lemma 12 -/

section step1

variable (hρ1 : g.ρ ≤ 1) {t : ℕ} (hE : ‖g.Et t‖ ≤ g.γ * g.a t / 16)
include hρ1 hE

omit hE in
/-- `a_t ≥ γ Σ A_i(t) - ‖E_t‖`, so `Σ A_i(t) ≤ (a_t + ‖E_t‖)/γ`. -/
lemma sumA_le : g.γ * ∑ i, g.Ac i t ≤ g.a t + ‖g.Et t‖ := by
  have h := congrArg (fun x => ⟪x, g.e₁⟫) (g.w_decomp t)
  rw [inner_add_left, sum_inner] at h
  have h1 : -‖g.Et t‖ ≤ ⟪g.Et t, g.e₁⟫ := by
    have := abs_real_inner_le_norm (g.Et t) g.e₁
    rw [g.sep.e₁_norm, mul_one] at this
    linarith [neg_abs_le ⟪g.Et t, g.e₁⟫]
  have h2 : g.γ * ∑ i, g.Ac i t ≤ ∑ i, ⟪g.Ac i t • g.z i, g.e₁⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left, mul_comm]
    exact mul_le_mul_of_nonneg_left (g.sep.sep i) (g.Ac_nonneg hρ1 i t)
  unfold a; linarith

omit hE in
/-- `Σ A_i(t) ≥ a_t - ‖E_t‖`, since `⟪z_i, e₁⟫ ≤ 1`. -/
lemma sumA_ge : g.a t - ‖g.Et t‖ ≤ ∑ i, g.Ac i t := by
  have h := congrArg (fun x => ⟪x, g.e₁⟫) (g.w_decomp t)
  rw [inner_add_left, sum_inner] at h
  have h1 : ⟪g.Et t, g.e₁⟫ ≤ ‖g.Et t‖ := by
    have := real_inner_le_norm (g.Et t) g.e₁
    rwa [g.sep.e₁_norm, mul_one] at this
  have h2 : ∑ i, ⟪g.Ac i t • g.z i, g.e₁⟫ ≤ ∑ i, g.Ac i t := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left]
    have := real_inner_le_norm (g.z i) g.e₁
    rw [g.sep.e₁_norm, mul_one] at this
    exact mul_le_of_le_one_right (g.Ac_nonneg hρ1 i t) (this.trans (g.sep.norm_le i))
  unfold a; linarith

/-- Step 1, (A.10): `‖w_t‖ ≤ 9 a_t/(8γ)` (the paper has `1.13 a_t/γ`). -/
lemma norm_w_le (ha : 0 ≤ g.a t) : ‖g.w t‖ ≤ 9 * g.a t / (8 * g.γ) := by
  have hγ := g.gamma_pos
  have hγ1 := g.gamma_le_one
  have h1 := g.sumA_le hρ1 (t := t)
  have h2 : ‖g.w t‖ ≤ ‖g.Et t‖ + ∑ i, g.Ac i t := by
    rw [g.w_decomp t]
    refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (g.Ac_nonneg hρ1 i t)]
    exact mul_le_of_le_one_right (g.Ac_nonneg hρ1 i t) (g.sep.norm_le i)
  -- `Σ A ≤ (a + γa/16)/γ`, `‖E‖ ≤ γ a/16 ≤ a/(16γ)`
  have h3 : ∑ i, g.Ac i t ≤ (g.a t + g.γ * g.a t / 16) / g.γ := by
    rw [le_div_iff₀ hγ]; linarith
  have h4 : g.γ * g.a t / 16 ≤ g.a t / (16 * g.γ) := by
    rw [le_div_iff₀ (by positivity)]
    have : g.γ * g.γ ≤ 1 := by nlinarith
    nlinarith
  have e : (g.a t + g.γ * g.a t / 16) / g.γ = g.a t / g.γ + g.a t / 16 := by
    field_simp
  have h5 : g.a t / 16 ≤ g.a t / (16 * g.γ) := by
    apply div_le_div_of_nonneg_left ha (by positivity)
    nlinarith
  have e2 : 9 * g.a t / (8 * g.γ) = g.a t / g.γ + g.a t / (16 * g.γ) + g.a t / (16 * g.γ) := by
    field_simp; ring
  linarith

end step1

end Traj

end LogReg
