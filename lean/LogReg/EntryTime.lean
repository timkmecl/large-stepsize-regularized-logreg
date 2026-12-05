/-
A quantitative version of Lemma 9, used in Theorem 3: an explicit bound on the time at
which GD enters `{P ≤ θ₀}`. The argument is the counting of Lemma 9 run on a finite window.

If from time `T₁` on `a_t ≥ A` and `m_min(w_{T₁}) ≥ -M₀`, then GD enters within
`T₁ + L₁ + J·M` steps, where
* `L₁ = ⌊32(1 + ln 2n)/γ⁴ + M₀/D + 1⌋ + 1` bounds the first stay (Step 5),
* `M = ⌊K_* - 2⌋ + 1 ≤ K_* - 1` bounds every later stay plus the jump,
* `J = ⌊ln(2η/(γA)) / ln(1 + γ²/2)⌋ + 1` bounds the number of jumps (Step 7).
-/
import LogReg.Lemma9

open Real Set Finset Filter Topology
open scoped RealInnerProductSpace

namespace LogReg

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {z : Fin n → E}

namespace WedgeHyp

variable {γ : ℝ} {e₁ e₂ : E} {η lam θ : ℝ}

/-- Bound on the first stay. -/
noncomputable def L1 (h : WedgeHyp z γ e₁ e₂ η lam θ) (M0 : ℝ) : ℕ :=
  ⌊32 * (1 + log (2 * n)) / γ ^ 4 + M0 / h.D + 1⌋₊ + 1

/-- Bound on each later stay, plus one. -/
noncomputable def Mn (γ : ℝ) (n : ℕ) : ℕ := ⌊Kstar γ n - 2⌋₊ + 1

/-- Bound on the number of jumps. -/
noncomputable def Jn (h : WedgeHyp z γ e₁ e₂ η lam θ) : ℕ :=
  ⌊log (2 * η / (γ * h.A)) / log (1 + γ ^ 2 / 2)⌋₊ + 1

/-- The entry-time bound `T₁ + L₁ + J·M`. -/
noncomputable def entryBound (h : WedgeHyp z γ e₁ e₂ η lam θ) (T1 : ℕ) (M0 : ℝ) : ℕ :=
  T1 + h.L1 M0 + h.Jn * Mn γ n

variable (h : WedgeHyp z γ e₁ e₂ η lam θ)
include h

/-- **Quantitative entry.** If `a_t ≥ A` from time `T₁` on (as long as GD has not entered),
and `m_min(w_{T₁}) ≥ -M₀`, then GD enters `{P ≤ θ₀}` by time `T₁ + L₁ + J·M`. -/
theorem entry_time (w : ℕ → E) (hw : ∀ t, w (t + 1) = gdStep z η lam (w t)) (T1 : ℕ)
    {M0 : ℝ} (hM0 : 0 ≤ M0)
    (haA : ∀ t, T1 ≤ t → (∀ s ≤ t, θ < P z η (w s)) → h.A ≤ ⟪w t, e₁⟫)
    (hm0 : (∀ s ≤ T1, θ < P z η (w s)) → -M0 ≤ mmin z (w T1)) :
    ∃ t ≤ h.entryBound T1 M0, P z η (w t) ≤ θ := by
  classical
  set B := h.entryBound T1 M0 with hBdef
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ t ≤ B, θ < P z η (w t) := fun t ht => hcon t ht
  have hρ := h.rho_pos
  have hρ1 := h.rho_le
  have hA := h.A_pos
  have hγ := h.gamma_pos
  have hγ2 := h.gamma_sq_le_one
  set ρ := η * lam with hρdef
  set a : ℕ → ℝ := fun t => ⟪w t, e₁⟫ with hadef
  have hast' : ∀ t, (1 - ρ) * a t ≤ a (t + 1) := by
    intro t; simp only [hadef]; rw [hw]; exact h.a_step' (w t)
  have haA' : ∀ t, T1 ≤ t → t ≤ B → h.A ≤ a t := fun t ht htB =>
    haA t ht fun s hs => hcon' s (hs.trans htB)
  have ha0 : ∀ t, T1 ≤ t → t ≤ B → 0 ≤ a t := fun t ht htB => hA.le.trans (haA' t ht htB)
  -- the wedge sign
  set sg : ℕ → ℝ := fun t => if inW γ e₁ e₂ 1 (w t) then 1 else -1 with hsgdef
  have hsgv : ∀ t, sg t = 1 ∨ sg t = -1 := by
    intro t; simp only [hsgdef]; split_ifs <;> simp
  have hsg : ∀ t, T1 ≤ t → t ≤ B → inW γ e₁ e₂ (sg t) (w t) := by
    intro t ht htB
    simp only [hsgdef]
    split_ifs with h1
    · exact h1
    · exact (h.wedge (w t) (haA' t ht htB) (hcon' t htB)).resolve_left h1
  set U : ℝ := 32 * (1 + log (2 * n)) / γ ^ 4 with hU
  have hpsiU : ∀ t ≤ B, psi h.D h.B (mmin z (w t)) ≤ U := fun t ht =>
    h.psi_upper (w t) (hcon' t ht)
  have hstay : ∀ t₀, T1 ≤ t₀ → ∀ L : ℕ, t₀ + L ≤ B → (∀ j ≤ L, sg (t₀ + j) = sg t₀) →
      psi h.D h.B (mmin z (w t₀)) + L ≤ psi h.D h.B (mmin z (w (t₀ + L))) := by
    intro t₀ ht₀ L
    induction L with
    | zero => intro _ _; simp
    | succ L ih =>
      intro hLB hj
      have ih' := ih (by omega) fun j hjL => hj j (by omega)
      have e1 : sg (t₀ + L) = sg t₀ := hj L (by omega)
      have e2 : sg (t₀ + (L + 1)) = sg t₀ := hj (L + 1) le_rfl
      have hW := hsg (t₀ + L) (by omega) (by omega)
      have hW' := hsg (t₀ + (L + 1)) (by omega) (by omega)
      rw [e1] at hW
      rw [e2, show t₀ + (L + 1) = t₀ + L + 1 by ring, hw] at hW'
      have hstep := h.psi_step (hsgv t₀) (w (t₀ + L)) (haA' _ (by omega) (by omega))
        (by rw [← hw]; exact haA' _ (by omega) (by omega)) (hcon' _ (by omega))
        (by rw [← hw]; exact hcon' _ (by omega)) hW hW'
      rw [← hw] at hstep
      rw [show t₀ + (L + 1) = t₀ + L + 1 by ring]
      push_cast
      linarith
  -- jumps
  set Jp : ℕ → Prop := fun r => T1 ≤ r ∧ r + 1 ≤ B ∧ sg (r + 1) ≠ sg r with hJp
  have hJneg : ∀ r, Jp r → sg (r + 1) = -sg r := by
    intro r ⟨_, _, hne⟩
    rcases hsgv r with h1 | h1 <;> rcases hsgv (r + 1) with h2 | h2 <;>
      rw [h1, h2] at hne ⊢ <;> first | exact absurd rfl hne | norm_num
  set L1 := h.L1 M0 with hL1
  set M := Mn γ n with hM
  set Jn := h.Jn with hJn
  have hB : B = T1 + L1 + Jn * M := rfl
  -- Step 5 (i): the first jump comes by time `T₁ + L₁`
  have hfirst : ∃ r, Jp r ∧ r + 1 ≤ T1 + L1 := by
    by_contra hno
    push Not at hno
    have hconst : ∀ j ≤ L1, sg (T1 + j) = sg T1 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have ih := ih (by omega)
        by_contra hne
        have := hno (T1 + j) ⟨by omega, by omega, by rw [← add_assoc] at hne; rwa [ih]⟩
        omega
    have h1 := hstay T1 le_rfl L1 (by omega) hconst
    have h2 := hpsiU (T1 + L1) (by omega)
    have h3 := psi_ge h.D_pos h.B_pos h.B_lt_D hM0
      (hm0 fun s hs => hcon' s (by omega))
    have h4 : U + M0 / h.D + 1 < L1 := by
      rw [hL1, WedgeHyp.L1]; push_cast; exact Nat.lt_floor_add_one _
    have : -M0 / h.D = -(M0 / h.D) := by ring
    linarith
  -- Step 5 (ii): after a jump, the next one comes within `M` steps
  have hKs := h.Kstar_ge
  have hMK : (M : ℝ) ≤ Kstar γ n - 1 := by
    rw [hM, Mn]; push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ Kstar γ n - 2)]
  have hDη : η / h.D = 4 * n / γ ^ 2 := by
    unfold D; have := h.eta_pos; have := h.n_pos'; field_simp
  have hnext : ∀ r, Jp r → r + 1 + M ≤ B → ∃ r', Jp r' ∧ r < r' ∧ r' ≤ r + M := by
    intro r hr hrB
    by_contra hno
    push Not at hno
    have hconst : ∀ j ≤ M, sg (r + 1 + j) = sg (r + 1) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have ih := ih (by omega)
        by_contra hne
        have := hno (r + 1 + j) ⟨by omega, by omega, by rw [← add_assoc] at hne; rwa [ih]⟩
          (by omega)
        omega
    have h1 := hstay (r + 1) (by omega) M hrB hconst
    have h2 := hpsiU (r + 1 + M) hrB
    have hjs : -η ≤ mmin z (w (r + 1)) := by
      have hW := hsg r hr.1 (by omega)
      have hW' := hsg (r + 1) (by omega) hr.2.1
      rw [hJneg r hr] at hW'
      rw [hw] at hW' ⊢
      have hσ : -sg r = 1 ∨ -sg r = -1 := by rcases hsgv r with h | h <;> simp [h]
      have hW2 : inW γ e₁ e₂ (-(-sg r)) (w r) := by rwa [neg_neg]
      exact h.jump_start hσ (w r) (haA' r hr.1 (by omega))
        (by rw [← hw]; exact haA' _ (by omega) hr.2.1)
        (by rw [← hw]; exact hcon' _ hr.2.1) hW2 hW'
    have h3 := psi_ge h.D_pos h.B_pos h.B_lt_D h.eta_pos.le hjs
    rw [show -η / h.D = -(η / h.D) by ring, hDη] at h3
    have hMgt : Kstar γ n - 2 < M := by rw [hM, Mn]; push_cast; exact Nat.lt_floor_add_one _
    have : (M : ℝ) ≤ Kstar γ n - 2 := by
      unfold Kstar; rw [hU] at h2; linarith
    linarith
  -- growth of `a` from one jump to the next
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
  have hjumpa : ∀ r, Jp r →
      (1 - ρ) * (1 + γ ^ 2) * a r ≤ a (r + 1) ∧ a (r + 1) ≤ 2 * η / γ := by
    intro r hr
    have hW := hsg r hr.1 (by omega)
    have hW' := hsg (r + 1) (by omega) hr.2.1
    rw [hJneg r hr, hw] at hW'
    have := h.jump (hsgv r) (w r) (ha0 r hr.1 (by omega)) hW hW'
    simp only [hadef]; rw [hw]; exact this
  have hgrow : ∀ r, Jp r → r + 1 + M ≤ B →
      ∃ r', Jp r' ∧ r' ≤ r + M ∧ (1 + γ ^ 2 / 2) * a (r + 1) ≤ a (r' + 1) := by
    intro r hr hrB
    obtain ⟨r', hr', hlt, hle⟩ := hnext r hr hrB
    refine ⟨r', hr', hle, ?_⟩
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
    have ha1 : 0 ≤ a (r + 1) := ha0 (r + 1) (by have := hr.1; omega) hr.2.1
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
  -- iterate, staying inside the window
  have hiter : ∀ j ≤ Jn, ∃ r, Jp r ∧ r + 1 ≤ T1 + L1 + j * M ∧
      (1 + γ ^ 2 / 2) ^ j * h.A ≤ a (r + 1) := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨r, hr, hrb⟩ := hfirst
      exact ⟨r, hr, by simpa using hrb, by simpa using haA' (r + 1) (by have := hr.1; omega) hr.2.1⟩
    | succ j ih =>
      obtain ⟨r, hr, hrb, hra⟩ := ih (by omega)
      have hrB : r + 1 + M ≤ B := by
        rw [hB]
        have : (j + 1) * M ≤ Jn * M := Nat.mul_le_mul_right _ hj
        have e : (j + 1) * M = j * M + M := by ring
        omega
      obtain ⟨r', hr', hle, hra'⟩ := hgrow r hr hrB
      refine ⟨r', hr', ?_, ?_⟩
      · have e : (j + 1) * M = j * M + M := by ring
        omega
      · rw [pow_succ]
        have := mul_le_mul_of_nonneg_left hra (by positivity : (0 : ℝ) ≤ 1 + γ ^ 2 / 2)
        nlinarith
  -- contradiction with the cap `a ≤ 2η/γ`
  obtain ⟨r, hr, -, hra⟩ := hiter Jn le_rfl
  have hcap := (hjumpa r hr).2
  have hq : 0 < log (1 + γ ^ 2 / 2) := by
    have : 0 < γ ^ 2 / 2 := by positivity
    exact log_pos (by linarith)
  have hX : 0 < 2 * η / (γ * h.A) := by have := h.eta_pos; positivity
  have hJbig : 2 * η / (γ * h.A) < (1 + γ ^ 2 / 2) ^ Jn := by
    have hlt : log (2 * η / (γ * h.A)) / log (1 + γ ^ 2 / 2) < Jn := by
      rw [hJn, WedgeHyp.Jn]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hq] at hlt
    rw [← exp_log hX, ← exp_log (by positivity : (0 : ℝ) < (1 + γ ^ 2 / 2) ^ Jn), log_pow]
    exact exp_lt_exp.2 (by linarith)
  have : 2 * η / γ < (1 + γ ^ 2 / 2) ^ Jn * h.A := by
    have := mul_lt_mul_of_pos_right hJbig hA
    have e : 2 * η / (γ * h.A) * h.A = 2 * η / γ := by field_simp
    linarith
  linarith

end WedgeHyp

end LogReg
