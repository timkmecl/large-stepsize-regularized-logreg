/-
Section 7, Lemma 11, Step 7: the projected process, and the phase lemma.

On a window `[s, t₁]` on which the stopping rule has not fired and `ρ(t₁ - s) ≤ δ_μ`, the
samples in `S` form a new process `p.sub` with parameters `(|S|, μ, c/2, 2Q, E+1)`:
`y'_i = P y_i`, `x'_k = q̂_{s+k} = P x_{s+k} - (1-ρ)^k P x_s`,
`H'_{i,k} = H_{i,s+k} + α_i p_{s+k} + (1-ρ)^k ⟪P x_s, y'_i⟫` and
`e'_k = P e_{s+k} + Σ_{i∉S} ω_{i,s+k} P y_i`, where `P = I - u uᵀ`. Its margins are those of
`p` (`subM`), (A1) holds because `α_i < 0` and `ν_t < 0` (the unregularized increment), and
its rank is at most `r - 1` (`sub_r`).

`phase` then combines Steps 6–8 with the bootstrap of Step 7: given a bound `ℓ` for the
length of every such projected process, with `ρ(ℓ + 1) ≤ δ_μ`, every phase starting at
`s` (with `b_s ≥ A_μ ln B`) ends at some `σ ≤ s + ℓ`, and either `σ = T` or
`b_σ ≥ (1 + μ²/16) b_s`.
-/
import LogReg.AuxPhase

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

namespace AuxProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {μ cl Q Eb : ℝ} (p : AuxProcess E m μ cl Q Eb)

/-! ### Reindexing `S` by `Fin |S|` -/

/-- The `j`-th element of `S`. -/
noncomputable def emb (s : ℕ) (j : Fin (p.S s).card) : Fin m := ((p.S s).equivFin.symm j : Fin m)

lemma emb_mem (s : ℕ) (j : Fin (p.S s).card) : p.emb s j ∈ p.S s :=
  ((p.S s).equivFin.symm j).2

lemma sum_emb {M : Type*} [AddCommMonoid M] (s : ℕ) (f : Fin m → M) :
    ∑ j, f (p.emb s j) = ∑ i ∈ p.S s, f i := by
  rw [← Finset.sum_coe_sort (p.S s) f]
  exact Equiv.sum_comp (p.S s).equivFin.symm (fun i => f i)

lemma sum_S_add_Sc' {M : Type*} [AddCommMonoid M] (s : ℕ) (f : Fin m → M) :
    ∑ i ∈ p.S s, f i + ∑ i ∈ p.Sc s, f i = ∑ i, f i :=
  Finset.sum_filter_add_sum_filter_not _ _ _

/-! ### The data of the projected process -/

/-- `y'_j = P y_{i_j}`. -/
noncomputable def suby (s : ℕ) (j : Fin (p.S s).card) : E := projU (p.u s) (p.y (p.emb s j))

/-- `H'_{j,k} = H_{i,s+k} + α_i p_{s+k} + (1-ρ)^k ⟪P x_s, y'_j⟫`. -/
noncomputable def subH (s : ℕ) (j : Fin (p.S s).card) (k : ℕ) : ℝ :=
  p.H (p.emb s j) (s + k) + p.al s (p.emb s j) * p.pc s (s + k) +
    (1 - p.ρ) ^ k * ⟪projU (p.u s) (p.x s), p.suby s j⟫

/-- `q̂_{s+k} = P x_{s+k} - (1-ρ)^k P x_s`. -/
noncomputable def subx (s k : ℕ) : E :=
  projU (p.u s) (p.x (s + k)) - (1 - p.ρ) ^ k • projU (p.u s) (p.x s)

/-- `e'_k = P e_{s+k} + Σ_{i∉S} ω_{i,s+k} P y_i`. -/
noncomputable def sube (s k : ℕ) : E :=
  projU (p.u s) (p.e (s + k)) + ∑ i ∈ p.Sc s, p.om i (s + k) • projU (p.u s) (p.y i)

/-- The margins of the projected process are those of `p`. -/
lemma subM {s : ℕ} (hu : ‖p.u s‖ = 1) (j : Fin (p.S s).card) (k : ℕ) :
    p.subH s j k + ⟪p.subx s k, p.suby s j⟫ = p.M (p.emb s j) (s + k) := by
  unfold subH subx suby M
  rw [inner_sub_left, real_inner_smul_left, inner_split hu (p.x (s + k)) (p.y (p.emb s j))]
  unfold pc al
  ring

/-! ### The projected process -/

section sub

variable (hρT : p.ρ * p.T ≤ 1 / 2) (hb : p.Big) {s : ℕ} (hs : s < p.T)
  (hbs : 16 / μ * log p.B ≤ p.b s) {t1 : ℕ} (ht1 : t1 ≤ p.T)
  (hgood : ∀ t, s < t → t < t1 → p.Good s t) (hρ1 : p.ρ * ((t1 - s : ℕ) : ℝ) ≤ μ ^ 2 / 64)

/-- Step 7: the projected process on the samples in `S`, over the window `[s, t₁]`. -/
noncomputable def sub : AuxProcess E (p.S s).card μ (cl / 2) (2 * Q) (Eb + 1) where
  y := p.suby s
  vstar := p.vstar
  B := p.B
  ρ := p.ρ
  T := t1 - s
  H := p.subH s
  x := p.subx s
  e := p.sube s
  mu_pos := p.mu_pos
  cl_pos := half_pos p.cl_pos
  Q_pos := by have := p.Q_pos; positivity
  Eb_nonneg := by have := p.Eb_nonneg; positivity
  B_ge := p.B_ge
  rho_nonneg := p.rho_nonneg
  norm_y j := (norm_projU_le (p.u_norm hρT hb hs hbs) _).trans (p.norm_y _)
  norm_vstar := p.norm_vstar
  margin j := by
    rw [suby, inner_projU_of_orth (p.vstar_u s)]; exact p.margin _
  H_zero j := by
    have h := p.subM (p.u_norm hρT hb hs hbs) j 0
    have hx0 : p.subx s 0 = 0 := by simp [subx]
    rw [hx0, inner_zero_left, add_zero, add_zero] at h
    rw [h]; exact (p.M_pos _ hs).le
  H_step j k hk := by
    have h1 := p.H_step (p.emb s j) (s + k) (by omega)
    have h2 := p.pc_succ s (t := s + k) (by omega)
    have hν := p.nu_neg hρT hb hs hbs ht1 hgood hρ1 (t := s + k) (by omega) (by omega)
    have hal : p.al s (p.emb s j) ≤ -p.kap s := (p.mem_S).1 (p.emb_mem s j)
    have hk0 := p.kap_pos hρT hb hs hbs
    have h3 : 0 ≤ p.al s (p.emb s j) * p.nu s (s + k) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hν.le
    have e : p.subH s j (k + 1) - (1 - p.ρ) * p.subH s j k =
        (p.H (p.emb s j) (s + k + 1) - (1 - p.ρ) * p.H (p.emb s j) (s + k)) +
          p.al s (p.emb s j) * p.nu s (s + k) := by
      unfold subH
      rw [show s + (k + 1) = s + k + 1 by omega, h2, pow_succ]
      ring
    linarith
  x_zero := by simp [subx]
  x_step k hk := by
    have hu := p.u_norm hρT hb hs hbs
    have hsum : ∑ j, omg p.B (p.subH s j k + ⟪p.subx s k, p.suby s j⟫) • p.suby s j =
        ∑ i ∈ p.S s, p.om i (s + k) • projU (p.u s) (p.y i) := by
      simp only [p.subM hu]
      exact p.sum_emb s (fun i => p.om i (s + k) • projU (p.u s) (p.y i))
    rw [hsum]
    have hall := p.sum_S_add_Sc' s (fun i => p.om i (s + k) • projU (p.u s) (p.y i))
    unfold subx sube
    rw [show s + (k + 1) = s + k + 1 by omega, p.x_succ (by omega : s + k < p.T), g,
      map_add, map_add, map_smul, map_sum]
    simp only [map_smul] at hall ⊢
    rw [← hall, pow_succ]
    module
  om_lt j k hk := by
    rw [p.subM (p.u_norm hρT hb hs hbs)]; exact p.om_lt' _ (by omega)
  c_ge k hk := by
    simp only [p.subM (p.u_norm hρT hb hs hbs)]
    rw [show ∑ j, omg p.B (p.M (p.emb s j) (s + k)) = ∑ j, p.om (p.emb s j) (s + k) from rfl,
      p.sum_emb s (fun i => p.om i (s + k))]
    exact p.sum_S_ge hρT hb hs hbs ht1 hgood hρ1 (t := s + k) (by omega) (by omega)
      (p.pc_bounds hρT hb hs hbs ht1 hgood hρ1 (s + k) (by omega) (by omega))
  x_le k hk := by
    have hu := p.u_norm hρT hb hs hbs
    have hβ := p.pow_mem hρT (k := k) (by omega)
    unfold subx
    calc ‖projU (p.u s) (p.x (s + k)) - (1 - p.ρ) ^ k • projU (p.u s) (p.x s)‖
        ≤ ‖projU (p.u s) (p.x (s + k))‖ + ‖(1 - p.ρ) ^ k • projU (p.u s) (p.x s)‖ :=
          norm_sub_le _ _
      _ ≤ Q * p.B + Q * p.B := by
          apply add_le_add ((norm_projU_le hu _).trans (p.x_le _ (by omega)))
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hβ.1])]
          exact (mul_le_of_le_one_left (norm_nonneg _) hβ.2).trans
            ((norm_projU_le hu _).trans (p.x_le s hs))
      _ = 2 * Q * p.B := by ring
  e_le k hk := by
    have hu := p.u_norm hρT hb hs hbs
    unfold sube
    have h1 : ‖projU (p.u s) (p.e (s + k))‖ ≤ Eb / p.B ^ 6 :=
      (norm_projU_le hu _).trans (p.e_le' (by omega))
    have h2 : ‖∑ i ∈ p.Sc s, p.om i (s + k) • projU (p.u s) (p.y i)‖ ≤
        ∑ i ∈ p.Sc s, p.om i (s + k) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.om_pos i _).le]
      exact mul_le_of_le_one_right (p.om_pos i _).le ((norm_projU_le hu _).trans (p.norm_y i))
    have h3 := p.sum_Sc_le hρT hb hs hbs ht1 hgood hρ1 (t := s + k) (by omega) (by omega)
      (p.pc_bounds hρT hb hs hbs ht1 hgood hρ1 (s + k) (by omega) (by omega))
    calc _ ≤ ‖projU (p.u s) (p.e (s + k))‖ +
          ‖∑ i ∈ p.Sc s, p.om i (s + k) • projU (p.u s) (p.y i)‖ := norm_add_le _ _
      _ ≤ (Eb + 1) / p.B ^ 6 := by rw [add_div]; linarith

@[simp] lemma sub_T : (p.sub hρT hb hs hbs ht1 hgood hρ1).T = t1 - s := rfl
@[simp] lemma sub_B : (p.sub hρT hb hs hbs ht1 hgood hρ1).B = p.B := rfl
@[simp] lemma sub_rho : (p.sub hρT hb hs hbs ht1 hgood hρ1).ρ = p.ρ := rfl

/-- Step 7, rank drop: the projected data have rank at most `r - 1`. -/
theorem sub_r (hxV : p.x s ∈ p.V) (hvV : p.vstar ∈ p.V) :
    (p.sub hρT hb hs hbs ht1 hgood hρ1).r + 1 ≤ p.r := by
  have hu := p.u_norm hρT hb hs hbs
  have huV : p.u s ∈ p.V := by
    unfold u xt
    refine Submodule.smul_mem _ _ ?_
    rw [projU_apply]
    exact Submodule.sub_mem _ hxV (Submodule.smul_mem _ _ hvV)
  have hle : (p.sub hρT hb hs hbs ht1 hgood hρ1).V ≤ p.V.map (projU (p.u s)) := by
    apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_map_of_mem (p.y_mem_V _)
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_map_projU hu huV
  unfold r
  omega

end sub

/-! ### The phase lemma -/

/-- **One phase (Steps 4–8).** Suppose every projected process with fewer samples, the same
`B` and `ρ`, `ρT ≤ 1/2` and rank below `r` lasts at most `ℓ` steps, and `ρ(ℓ + 1) ≤ δ_μ`.
Then a phase starting at `s < T` with `b_s ≥ A_μ ln B` ends at some `σ ≤ min(T, s + ℓ)`,
and either `σ = T` or `b_σ ≥ (1 + μ²/16) b_s`. -/
theorem phase (hρT : p.ρ * p.T ≤ 1 / 2) (hb : p.Big) (hxV : ∀ t, p.x t ∈ p.V)
    (hvV : p.vstar ∈ p.V) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hρℓ : p.ρ * (ℓ + 1) ≤ μ ^ 2 / 64)
    (hsub : ∀ (m' : ℕ) (q : AuxProcess E m' μ (cl / 2) (2 * Q) (Eb + 1)), m' < m →
      q.B = p.B → q.ρ = p.ρ → q.ρ * q.T ≤ 1 / 2 → q.r + 1 ≤ p.r → (q.T : ℝ) ≤ ℓ)
    {s : ℕ} (hs : s < p.T) (hbs : 16 / μ * log p.B ≤ p.b s) :
    ∃ σ, s < σ ∧ σ ≤ p.T ∧ ((σ - s : ℕ) : ℝ) ≤ ℓ ∧
      (σ = p.T ∨ (1 + μ ^ 2 / 16) * p.b s ≤ p.b σ) := by
  classical
  have hμ := p.mu_pos
  have hm := p.m_pos (by omega)
  have hμ1 := p.mu_le_one hm
  -- the stopping time `σ`
  have hex : ∃ t, s < t ∧ (t = p.T ∨ (t < p.T ∧ ¬ p.Good s t)) := ⟨p.T, hs, Or.inl rfl⟩
  set σ := Nat.find hex with hσ
  have hσspec := Nat.find_spec hex
  rw [← hσ] at hσspec
  have hσT : σ ≤ p.T := by
    rw [hσ]; exact Nat.find_min' hex ⟨hs, Or.inl rfl⟩
  have hgoodσ : ∀ t, s < t → t < σ → p.Good s t := by
    intro t hst htσ
    have := Nat.find_min hex (by rw [← hσ]; exact htσ)
    push Not at this
    exact (this hst).2 (by omega) |> fun h => h
  -- the window `[s, t₁]` with `t₁ = min(σ, s + K)`, `K = ⌊ℓ⌋ + 1`
  set K := ⌊ℓ⌋₊ + 1 with hK
  set t1 := min σ (s + K) with ht1
  have hKℓ : (K : ℝ) ≤ ℓ + 1 := by
    rw [hK]; push_cast; linarith [Nat.floor_le hℓ]
  have hρ1 : p.ρ * ((t1 - s : ℕ) : ℝ) ≤ μ ^ 2 / 64 := by
    have : ((t1 - s : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : t1 - s ≤ K)
    have := mul_le_mul_of_nonneg_left (this.trans hKℓ) p.rho_nonneg
    linarith
  have ht1T : t1 ≤ p.T := by omega
  have hgood1 : ∀ t, s < t → t < t1 → p.Good s t := fun t h1 h2 => hgoodσ t h1 (by omega)
  -- Step 7: the projected process gives `t₁ - s ≤ ℓ`
  have hlen : ((t1 - s : ℕ) : ℝ) ≤ ℓ := by
    have hqT : (p.sub hρT hb hs hbs ht1T hgood1 hρ1).ρ *
        (p.sub hρT hb hs hbs ht1T hgood1 hρ1).T ≤ 1 / 2 := by
      simp only [sub_rho, sub_T]
      have : μ ^ 2 / 64 ≤ 1 / 2 := by nlinarith
      linarith
    have h := hsub (p.S s).card (p.sub hρT hb hs hbs ht1T hgood1 hρ1)
      (p.S_card_lt hρT hb hs hbs) (p.sub_B hρT hb hs hbs ht1T hgood1 hρ1)
      (p.sub_rho hρT hb hs hbs ht1T hgood1 hρ1) hqT
      (p.sub_r hρT hb hs hbs ht1T hgood1 hρ1 (hxV s) hvV)
    rw [sub_T] at h
    exact h
  -- bootstrap: `t₁ - s ≤ ℓ < K`, so `t₁ = σ`
  have hlt : ((t1 - s : ℕ) : ℝ) < K := by
    rw [hK]; push_cast; linarith [Nat.lt_floor_add_one ℓ]
  have hσ1 : t1 = σ := by
    have : t1 - s < K := by exact_mod_cast hlt
    omega
  have hsσ : s < σ := hσspec.1
  refine ⟨σ, hsσ, hσT, by rw [← hσ1]; exact hlen, ?_⟩
  rcases hσspec.2 with h | ⟨hlt', hbad⟩
  · exact Or.inl h
  · right
    exact p.b_growth hρT hb hs hbs hsσ hlt' (by rw [← hσ1]; exact hρ1) hbad

end AuxProcess

end LogReg
