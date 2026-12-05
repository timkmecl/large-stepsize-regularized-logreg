/-
Section 7, Lemma 11, Step 3: the rank-one case.

If all `y_i` are positive multiples of one unit vector `u`, the margins satisfy
`M_{i,t+1} ≥ (1-ρ) M_{i,t} + θ c_t` with `θ = μ²/2`, the total weight decays like
`c_t ≤ 2 c_s exp(-(3θ/8) Σ_{s≤j<t} c_j)`, and so `T ≤ 2 + 8 ln⁺(2C₀/c)/(3θc)` with
`C₀ = 16/(3eθ)`, uniformly in `B`.

`rank_one_core` is the argument with `y_i = β_i u` given. `rank_one` is Lemma 11 for data
of rank one (`finrank (span {y_i}) = 1`), with explicit `B₀` and `ε_*`.
-/
import LogReg.AuxProcess

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

/-- `x e^{-ax} ≤ 1/(ae)` for `a > 0`. -/
lemma mul_exp_neg_le {a : ℝ} (ha : 0 < a) (x : ℝ) : x * exp (-(a * x)) ≤ 1 / (a * exp 1) := by
  have h := add_one_le_exp (a * x - 1)
  rw [sub_add_cancel, exp_sub] at h
  have hE := exp_pos 1
  have hx := exp_pos (a * x)
  -- `a x ≤ e^{ax}/e`, so `x ≤ e^{ax}/(a e)`
  have h2 : x ≤ exp (a * x) / (a * exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hE] at h
    linarith
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ hx]
  calc x ≤ exp (a * x) / (a * exp 1) := h2
    _ = 1 / (a * exp 1) * exp (a * x) := by ring

/-- `Σ a_i^p ≤ m^{1-p} (Σ a_i)^p` for `0 ≤ p ≤ 1` (Jensen). -/
lemma sum_rpow_le {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ i, a i ^ p ≤ (m : ℝ) ^ (1 - p) * (∑ i, a i) ^ p := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hJ := mean_rpow_le hm a ha h0 h1
  have hS : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  rw [mul_rpow (by positivity) hS] at hJ
  have := mul_le_mul_of_nonneg_left hJ hm'.le
  rw [← mul_assoc, ← mul_assoc, show (m : ℝ) * (1 / m) = 1 by field_simp, one_mul] at this
  rw [rpow_one_sub_eq hm']
  linarith

namespace AuxProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {μ cl Q Eb : ℝ} (p : AuxProcess E m μ cl Q Eb)

section core

variable {u : E} {β : Fin m → ℝ} (hu : ‖u‖ = 1) (hy : ∀ i, p.y i = β i • u)
  (hβ : ∀ i, μ ≤ β i)

include hu hy in
lemma inner_u_y (i : Fin m) : ⟪u, p.y i⟫ = β i := by
  rw [hy, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring

include hy in
lemma inner_x_y (t : ℕ) (i : Fin m) : ⟪p.x t, p.y i⟫ = β i * ⟪p.x t, u⟫ := by
  rw [hy, real_inner_smul_right]

variable (hE : Eb / p.B ^ 6 ≤ μ * cl / 2) (hρT : p.ρ * p.T ≤ 1 / 2)
include hu hy hβ hE hρT

omit hρT in
/-- Step 3: `M_{i,t+1} ≥ (1-ρ) M_{i,t} + θ c_t` with `θ = μ²/2`. -/
lemma M_step (i : Fin m) {t : ℕ} (ht : t < p.T) :
    (1 - p.ρ) * p.M i t + μ ^ 2 / 2 * p.c t ≤ p.M i (t + 1) := by
  have hv : ∀ j, μ ≤ ⟪u, p.y j⟫ := fun j => (p.inner_u_y hu hy j).symm ▸ hβ j
  have hst := p.coord_step hE hu.le hv ht
  have hH := p.H_step i t ht
  have hμ := p.mu_pos
  have hβi : 0 ≤ β i := le_trans hμ.le (hβ i)
  have hc := p.c_nonneg t
  unfold M
  rw [p.inner_x_y hy, p.inner_x_y hy]
  have h1 := mul_le_mul_of_nonneg_left hst hβi
  have h2 : μ * (μ / 2 * p.c t) ≤ β i * (μ / 2 * p.c t) :=
    mul_le_mul_of_nonneg_right (hβ i) (by positivity)
  have e : β i * ((1 - p.ρ) * ⟪p.x t, u⟫ + μ / 2 * p.c t) =
      (1 - p.ρ) * (β i * ⟪p.x t, u⟫) + β i * (μ / 2 * p.c t) := by ring
  have e2 : μ * (μ / 2 * p.c t) = μ ^ 2 / 2 * p.c t := by ring
  linarith

/-- Iterating: `M_{i,s+k} ≥ (1-ρ)^k (M_{i,s} + θ Σ_{j<k} c_{s+j})`. -/
lemma M_iter (i : Fin m) (s : ℕ) : ∀ k, s + k ≤ p.T →
    (1 - p.ρ) ^ k * (p.M i s + μ ^ 2 / 2 * ∑ j ∈ Finset.range k, p.c (s + j)) ≤ p.M i (s + k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hlt : s + k < p.T := by omega
    have ih := ih (by omega)
    have h1 := p.one_sub_rho_nonneg hρT (by omega)
    have hpow := (p.pow_mem hρT (k := k + 1) (by omega)).2
    have hθc : 0 ≤ μ ^ 2 / 2 * p.c (s + k) := by
      have := p.c_nonneg (s + k); positivity
    have hst := p.M_step hu hy hβ hE i hlt
    have h2 := mul_le_mul_of_nonneg_left ih h1
    have h3 : (1 - p.ρ) ^ (k + 1) * (μ ^ 2 / 2 * p.c (s + k)) ≤ μ ^ 2 / 2 * p.c (s + k) :=
      mul_le_of_le_one_left hθc hpow
    rw [Finset.sum_range_succ, show s + (k + 1) = s + k + 1 by ring, pow_succ']
    have e : (1 - p.ρ) * (1 - p.ρ) ^ k * (p.M i s + μ ^ 2 / 2 *
        (∑ j ∈ Finset.range k, p.c (s + j) + p.c (s + k))) =
        (1 - p.ρ) * ((1 - p.ρ) ^ k * (p.M i s + μ ^ 2 / 2 *
          ∑ j ∈ Finset.range k, p.c (s + j))) +
        (1 - p.ρ) ^ (k + 1) * (μ ^ 2 / 2 * p.c (s + k)) := by ring
    rw [e]
    linarith

/-- With `β' = (1-ρ)^k` and `S = Σ_{j<k} c_{s+j}`:
`ω_{i,s+k} ≤ 2 e^{-β'θS} B^{1-β'} ω_{i,s}^{β'}`. -/
lemma om_le (i : Fin m) {s k : ℕ} (hs : s < p.T) (hk : s + k ≤ p.T) :
    p.om i (s + k) ≤ 2 * exp (-((1 - p.ρ) ^ k * (μ ^ 2 / 2 *
      ∑ j ∈ Finset.range k, p.c (s + j)))) *
      (p.B ^ (1 - (1 - p.ρ) ^ k) * p.om i s ^ ((1 - p.ρ) ^ k)) := by
  have hpow := p.pow_mem hρT (k := k) (by omega)
  set β' := (1 - p.ρ) ^ k with hβ'
  set S := ∑ j ∈ Finset.range k, p.c (s + j)
  have hMs := p.M_pos i hs
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => p.c_nonneg _
  have hB := p.B_pos
  have h1 : p.om i (s + k) ≤ omg p.B (β' * p.M i s + β' * (μ ^ 2 / 2 * S)) := by
    apply omg_anti hB.le
    have := p.M_iter hu hy hβ hE hρT i s k hk
    linarith [show β' * (p.M i s + μ ^ 2 / 2 * S) = β' * p.M i s + β' * (μ ^ 2 / 2 * S) by ring]
  have h2 := omg_add_le hB.le (mul_nonneg (by linarith [hpow.1] : (0 : ℝ) ≤ β') hMs.le) (β' * (μ ^ 2 / 2 * S))
  have h3 := omg_mul_le hB (p.M i s) (β := β') (by linarith [hpow.1]) hpow.2
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * exp (-(β' * (μ ^ 2 / 2 * S))))
  exact h1.trans (h2.trans h4)

/-- Step 3, main estimate: `c_{s+k} ≤ 2 c_s exp(-(3θ/8) Σ_{j<k} c_{s+j})`, provided
`ρ ln(mB/c) ≤ θc/8`. -/
theorem c_decay (hρL : p.ρ * log (m * p.B / cl) ≤ μ ^ 2 * cl / 16) {s k : ℕ} (hs : s < p.T)
    (hk : s + k ≤ p.T) :
    p.c (s + k) ≤ 2 * p.c s * exp (-(3 * μ ^ 2 / 16 * ∑ j ∈ Finset.range k, p.c (s + j))) := by
  have hpow := p.pow_mem hρT (k := k) (by omega)
  have hak : 1 - (1 - p.ρ) ^ k ≤ k * p.ρ := by
    have := p.one_sub_le_pow hρT (k := k) (by omega); linarith
  set β' := (1 - p.ρ) ^ k with hβ'
  set S := ∑ j ∈ Finset.range k, p.c (s + j) with hSdef
  set a := 1 - β' with ha
  have hB := p.B_pos
  have hm := p.m_pos (by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcs := p.c_pos hs
  have hcl := p.cl_pos
  have hμ := p.mu_pos
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => p.c_nonneg _
  have ha0 : 0 ≤ a := by linarith [hpow.2]
  -- sum the bounds over `i`
  have hsum : p.c (s + k) ≤ 2 * exp (-(β' * (μ ^ 2 / 2 * S))) *
      (p.B ^ a * ((m : ℝ) ^ a * p.c s ^ β')) := by
    calc p.c (s + k) = ∑ i, p.om i (s + k) := rfl
      _ ≤ ∑ i, 2 * exp (-(β' * (μ ^ 2 / 2 * S))) * (p.B ^ a * p.om i s ^ β') :=
          Finset.sum_le_sum fun i _ => p.om_le hu hy hβ hE hρT i hs hk
      _ = 2 * exp (-(β' * (μ ^ 2 / 2 * S))) * (p.B ^ a * ∑ i, p.om i s ^ β') := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * exp (-(β' * (μ ^ 2 / 2 * S))) * (p.B ^ a * ((m : ℝ) ^ a * p.c s ^ β')) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := sum_rpow_le hm (fun i => p.om i s) (fun i => (p.om_pos i s).le)
            (by linarith [hpow.1]) hpow.2
          simpa [c, ha] using this
  -- `B^a m^a c_s^{1-a} = c_s (mB/c_s)^a ≤ c_s exp(a ln(mB/c))`
  have hX : p.B ^ a * ((m : ℝ) ^ a * p.c s ^ β') = p.c s * (m * p.B * (1 / p.c s)) ^ a := by
    rw [show β' = 1 - a by ring, rpow_one_sub_eq hcs, mul_rpow (by positivity) (by positivity),
      mul_rpow hm'.le hB.le]
    ring
  have hcl_lt : cl < m * p.B := by
    have := p.c_lt hs; have := p.c_ge' hs; linarith
  have hL0 : 0 ≤ log (m * p.B / cl) := log_nonneg (by rw [le_div_iff₀ hcl]; linarith)
  have hXle : (m * p.B * (1 / p.c s)) ^ a ≤ exp (a * log (m * p.B / cl)) := by
    apply rpow_le_exp_of_mul_log_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ ha0
    apply log_le_log (by positivity)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) hcl (p.c_ge' hs)
  -- `a ln(mB/c) ≤ kρ ln(mB/c) ≤ θ c k/8 ≤ θ S/8`
  have hSk : k * cl ≤ S := by
    calc (k : ℝ) * cl = ∑ _j ∈ Finset.range k, cl := by simp
      _ ≤ S := Finset.sum_le_sum fun j hj => p.c_ge' (by rw [Finset.mem_range] at hj; omega)
  have hexp1 : a * log (m * p.B / cl) ≤ μ ^ 2 / 16 * S := by
    calc a * log (m * p.B / cl) ≤ k * p.ρ * log (m * p.B / cl) :=
          mul_le_mul_of_nonneg_right hak hL0
      _ = k * (p.ρ * log (m * p.B / cl)) := by ring
      _ ≤ k * (μ ^ 2 * cl / 16) := mul_le_mul_of_nonneg_left hρL (by positivity)
      _ = μ ^ 2 / 16 * (k * cl) := by ring
      _ ≤ μ ^ 2 / 16 * S := mul_le_mul_of_nonneg_left hSk (by positivity)
  -- `β' ≥ 1/2`
  have hexp2 : -(β' * (μ ^ 2 / 2 * S)) ≤ -(μ ^ 2 / 4 * S) := by
    have := mul_le_mul_of_nonneg_right hpow.1 (by positivity : (0 : ℝ) ≤ μ ^ 2 / 2 * S)
    linarith
  calc p.c (s + k) ≤ 2 * exp (-(β' * (μ ^ 2 / 2 * S))) *
        (p.c s * (m * p.B * (1 / p.c s)) ^ a) := by rw [← hX]; exact hsum
    _ ≤ 2 * exp (-(μ ^ 2 / 4 * S)) * (p.c s * exp (μ ^ 2 / 16 * S)) := by
        apply mul_le_mul (by gcongr) _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ hcs.le
        exact hXle.trans (exp_le_exp.2 hexp1)
    _ = 2 * p.c s * exp (-(3 * μ ^ 2 / 16 * S)) := by
        rw [mul_comm (p.c s), ← mul_assoc, mul_assoc 2, ← exp_add]; ring_nf

/-- Step 3 (rank one): `T ≤ 2 + 8 ln⁺(2C₀/c)/(3θc)` with `θ = μ²/2` and `C₀ = 16/(3eθ)`. -/
theorem rank_one_core (hρL : p.ρ * log (m * p.B / cl) ≤ μ ^ 2 * cl / 16) :
    (p.T : ℝ) ≤ 2 + 8 * max 0 (log (2 * (16 / (3 * exp 1 * (μ ^ 2 / 2))) / cl)) /
      (3 * (μ ^ 2 / 2) * cl) := by
  have hμ := p.mu_pos
  have hcl := p.cl_pos
  have hpos : 0 ≤ 8 * max 0 (log (2 * (16 / (3 * exp 1 * (μ ^ 2 / 2))) / cl)) /
      (3 * (μ ^ 2 / 2) * cl) := by
    have := le_max_left 0 (log (2 * (16 / (3 * exp 1 * (μ ^ 2 / 2))) / cl)); positivity
  by_cases hT : p.T < 3
  · have : (p.T : ℝ) ≤ 2 := by exact_mod_cast (by omega : p.T ≤ 2)
    linarith
  push Not at hT
  set C0 := 16 / (3 * exp 1 * (μ ^ 2 / 2)) with hC0
  -- `c_1 ≤ C₀`
  have hc1 : p.c 1 ≤ C0 := by
    have h := p.c_decay hu hy hβ hE hρT hρL (s := 0) (k := 1) (by omega) (by omega)
    simp only [zero_add, Finset.sum_range_one] at h
    have h2 := mul_exp_neg_le (a := 3 * μ ^ 2 / 16) (by positivity) (p.c 0)
    have e : 2 * (1 / (3 * μ ^ 2 / 16 * exp 1)) = C0 := by rw [hC0]; field_simp
    have : 2 * p.c 0 * exp (-(3 * μ ^ 2 / 16 * p.c 0)) ≤ 2 * (1 / (3 * μ ^ 2 / 16 * exp 1)) := by
      linarith
    linarith
  -- `c ≤ c_{T-1} ≤ 2 C₀ exp(-(3θ/8) c (T-2))`
  have hk : 1 + (p.T - 2) = p.T - 1 := by omega
  have h := p.c_decay hu hy hβ hE hρT hρL (s := 1) (k := p.T - 2) (by omega) (by omega)
  rw [hk] at h
  have hcT := p.c_ge' (t := p.T - 1) (by omega)
  set S := ∑ j ∈ Finset.range (p.T - 2), p.c (1 + j)
  have hSk : ((p.T - 2 : ℕ) : ℝ) * cl ≤ S := by
    calc ((p.T - 2 : ℕ) : ℝ) * cl = ∑ _j ∈ Finset.range (p.T - 2), cl := by simp
      _ ≤ S := Finset.sum_le_sum fun j hj => p.c_ge' (by rw [Finset.mem_range] at hj; omega)
  have hcast : ((p.T - 2 : ℕ) : ℝ) = p.T - 2 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hSk
  have hc0 : 0 < p.c 1 := p.c_pos (by omega)
  have h3 : cl ≤ 2 * C0 * exp (-(3 * μ ^ 2 / 16 * (cl * (p.T - 2)))) := by
    calc cl ≤ 2 * p.c 1 * exp (-(3 * μ ^ 2 / 16 * S)) := hcT.trans h
      _ ≤ 2 * C0 * exp (-(3 * μ ^ 2 / 16 * (cl * (p.T - 2)))) := by
          apply mul_le_mul (by linarith) (exp_le_exp.2 _) (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left hSk (by positivity : (0 : ℝ) ≤ 3 * μ ^ 2 / 16)
          linarith
  -- take logarithms
  have hC0p : 0 < C0 := by rw [hC0]; positivity
  have hlog := log_le_log hcl h3
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
  have hlog2 : 3 * μ ^ 2 / 16 * (cl * (p.T - 2)) ≤ log (2 * C0 / cl) := by
    rw [log_div (by positivity) hcl.ne']; linarith
  have h4 : ((p.T : ℝ) - 2) ≤ 8 * max 0 (log (2 * C0 / cl)) / (3 * (μ ^ 2 / 2) * cl) := by
    rw [le_div_iff₀ (by positivity)]
    have := le_max_right 0 (log (2 * C0 / cl))
    nlinarith
  linarith

end core

/-! ### Lemma 11 for data of rank one -/

/-- If all `y_i` are multiples of a unit vector and `⟪v⋆, y_i⟫ ≥ μ`, then they are
`β_i u` with `β_i ≥ μ`, for a suitably oriented unit vector `u`. -/
lemma orient {u0 : E} (hu0 : ‖u0‖ = 1) {α : Fin m → ℝ} (hy : ∀ i, p.y i = α i • u0) :
    ∃ u : E, ∃ β : Fin m → ℝ, ‖u‖ = 1 ∧ (∀ i, p.y i = β i • u) ∧ ∀ i, μ ≤ β i := by
  have hμ := p.mu_pos
  have key : ∀ (u : E) (β : Fin m → ℝ), ‖u‖ = 1 → (∀ i, p.y i = β i • u) →
      0 ≤ ⟪p.vstar, u⟫ → ∀ i, μ ≤ β i := by
    intro u β hu hyu hk i
    have h1 := p.margin i
    rw [hyu, real_inner_smul_right] at h1
    have h2 : ⟪p.vstar, u⟫ ≤ 1 := by
      have := real_inner_le_norm p.vstar u
      rw [p.norm_vstar, hu, one_mul] at this; exact this
    have hβ : 0 < β i := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc hk
      linarith
    nlinarith
  by_cases hk : 0 ≤ ⟪p.vstar, u0⟫
  · exact ⟨u0, α, hu0, hy, key u0 α hu0 hy hk⟩
  · push Not at hk
    have hyu : ∀ i, p.y i = (-α i) • (-u0) := fun i => by rw [hy, neg_smul_neg]
    have hn : ‖-u0‖ = 1 := by rw [norm_neg, hu0]
    refine ⟨-u0, fun i => -α i, hn, hyu, key (-u0) _ hn hyu ?_⟩
    rw [inner_neg_right]; linarith

/-- Data of rank one are multiples of one unit vector. -/
lemma exists_unit_of_rank_one
    (hr : finrank ℝ (Submodule.span ℝ (Set.range p.y)) = 1) :
    ∃ u0 : E, ∃ α : Fin m → ℝ, ‖u0‖ = 1 ∧ ∀ i, p.y i = α i • u0 := by
  obtain ⟨v, hv, hall⟩ := finrank_eq_one_iff'.1 hr
  have hv' : (v : E) ≠ 0 := fun h => hv (Subtype.ext h)
  have hn : 0 < ‖(v : E)‖ := norm_pos_iff.2 hv'
  have hmem : ∀ i, ∃ a : ℝ, p.y i = a • (v : E) := by
    intro i
    obtain ⟨a, ha⟩ := hall ⟨p.y i, Submodule.subset_span (Set.mem_range_self i)⟩
    exact ⟨a, by simpa using (congrArg Subtype.val ha).symm⟩
  choose a ha using hmem
  refine ⟨‖(v : E)‖⁻¹ • (v : E), fun i => a i * ‖(v : E)‖, ?_, fun i => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [ha i, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]

/-- The constant of Lemma 11 in rank one: `2 + 8 ln⁺(2C₀/c)/(3θc)`. -/
noncomputable def Crank1 (μ cl : ℝ) : ℝ :=
  2 + 8 * max 0 (log (2 * (16 / (3 * exp 1 * (μ ^ 2 / 2))) / cl)) / (3 * (μ ^ 2 / 2) * cl)

/-- The threshold `B₀ = 1 + 2E/(μc)`, which gives `E B⁻⁶ ≤ μc/2`. -/
noncomputable def B0rank1 (μ cl Eb : ℝ) : ℝ := 1 + 2 * Eb / (μ * cl)

/-- The constant `ε_* = μ²c/(16(1 + ln⁺(m/c)))`. -/
noncomputable def epsRank1 (m : ℕ) (μ cl : ℝ) : ℝ :=
  μ ^ 2 * cl / (16 * (1 + max 0 (log (m / cl))))

omit p in
lemma hE_of_B0 (q : AuxProcess E m μ cl Q Eb) (hB0 : B0rank1 μ cl Eb ≤ q.B) :
    Eb / q.B ^ 6 ≤ μ * cl / 2 := by
  have hB := q.B_pos
  have hB1 := q.one_le_B
  have hK : 0 < μ * cl := mul_pos q.mu_pos q.cl_pos
  have hEb := q.Eb_nonneg
  have h1 : 2 * Eb / (μ * cl) ≤ q.B := by unfold B0rank1 at hB0; linarith
  have h2 : q.B ≤ q.B ^ 6 := by
    calc q.B = q.B ^ 1 := (pow_one _).symm
      _ ≤ q.B ^ 6 := pow_le_pow_right₀ hB1 (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hK] at h1
  nlinarith

/-- **Lemma 11, rank one.** For a process satisfying (A1)–(A3) whose data span a line, with
`B ≥ B₀ = 1 + 2E/(μc)`, `ρT ≤ 1/2` and `ρ(1 + ln B) ≤ ε_* = μ²c/(16(1 + ln⁺(m/c)))`:
`T ≤ 2 + 8 ln⁺(2C₀/c)/(3θc)`, with `θ = μ²/2` and `C₀ = 16/(3eθ)`. -/
theorem rank_one (hr : finrank ℝ (Submodule.span ℝ (Set.range p.y)) = 1)
    (hB0 : B0rank1 μ cl Eb ≤ p.B) (hρT : p.ρ * p.T ≤ 1 / 2)
    (hε : p.ρ * (1 + log p.B) ≤ epsRank1 m μ cl) :
    (p.T : ℝ) ≤ Crank1 μ cl := by
  have hμ := p.mu_pos
  have hcl := p.cl_pos
  rcases Nat.eq_zero_or_pos p.T with hT | hT
  · rw [hT]; unfold Crank1
    have := le_max_left 0 (log (2 * (16 / (3 * exp 1 * (μ ^ 2 / 2))) / cl))
    have : 0 ≤ 8 * max 0 (log (2 * (16 / (3 * exp 1 * (μ ^ 2 / 2))) / cl)) /
      (3 * (μ ^ 2 / 2) * cl) := by positivity
    push_cast; linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast p.m_pos hT
  have hB := p.B_pos
  -- `ρ ln(mB/c) ≤ ρ (1 + ln B)(1 + ln⁺(m/c)) ≤ μ²c/16`
  have hρL : p.ρ * log (m * p.B / cl) ≤ μ ^ 2 * cl / 16 := by
    set b := max 0 (log (m / cl))
    have hb : 0 ≤ b := le_max_left _ _
    have hlogB := p.one_le_log_B
    have hsplit : log (m * p.B / cl) ≤ (1 + log p.B) * (1 + b) := by
      rw [show (m : ℝ) * p.B / cl = m / cl * p.B by ring,
        log_mul (by positivity) hB.ne']
      have := le_max_right 0 (log (m / cl))
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hsplit p.rho_nonneg
    have h2 := mul_le_mul_of_nonneg_right hε (by linarith : (0 : ℝ) ≤ 1 + b)
    have e : epsRank1 m μ cl * (1 + b) = μ ^ 2 * cl / 16 := by
      unfold epsRank1; field_simp; rfl
    have e2 : p.ρ * ((1 + log p.B) * (1 + b)) = p.ρ * (1 + log p.B) * (1 + b) := by ring
    linarith
  obtain ⟨u0, α, hu0, hy0⟩ := p.exists_unit_of_rank_one hr
  obtain ⟨u, β, hu, hy, hβ⟩ := p.orient hu0 hy0
  exact p.rank_one_core hu hy hβ (hE_of_B0 p hB0) hρT hρL

/-- **Lemma 11 for data of rank one, in the paper's form.** There are constants `C`, `B₀` and
`ε_* > 0`, depending only on `(m, μ, c, E)`, such that every process satisfying
(A1)–(A4) whose data have rank one (`r = 1`, so `(1 + ln B)^{max{1, r-2}} = 1 + ln B`) and
`B ≥ B₀` has `T ≤ C = C (1 + ln B)^{r-1}`. -/
theorem lemma11_rank_one.{u} (m : ℕ) (μ cl Q Eb : ℝ) (hμ : 0 < μ) (hcl : 0 < cl) :
    ∃ C B0 εstar : ℝ, 0 < εstar ∧ ∀ (E' : Type u) [NormedAddCommGroup E']
      [InnerProductSpace ℝ E'] (p : AuxProcess E' m μ cl Q Eb),
      finrank ℝ (Submodule.span ℝ (Set.range p.y)) = 1 → B0 ≤ p.B →
      p.ρ * p.T ≤ 1 / 2 → p.ρ * (1 + log p.B) ≤ εstar →
      (p.T : ℝ) ≤ C * (1 + log p.B) ^ (1 - 1 : ℕ) := by
  refine ⟨Crank1 μ cl, B0rank1 μ cl Eb, epsRank1 m μ cl, ?_, fun E' _ _ p hr hB0 hρT hε => ?_⟩
  · unfold epsRank1
    have := le_max_left 0 (log (m / cl))
    positivity
  · simpa using p.rank_one hr hB0 hρT hε

end AuxProcess

end LogReg
