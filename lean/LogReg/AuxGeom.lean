/-
Section 7, Lemma 11: linear algebra for Steps 1, 5, 7 and 8.

* `projU u x = x - ⟪u, x⟫ u`, the projection `I - u uᵀ` for a unit vector `u`, with its
  norm bound, the splitting `⟪x, y⟫ = ⟪P x, P y⟫ + ⟪x, u⟫⟪u, y⟫`, and the decomposition
  `x = ⟪v, x⟫ v + ⟪u, x⟫ u + P_u P_v x` for orthonormal `u, v`.
* The rank drop: if `u ∈ V` is nonzero, `dim P_u(V) ≤ dim V - 1`.
* Step 1: replacing `x_t`, `e_t` by their projections onto `V = span{y_i}`, and `v⋆` by its
  normalized projection, gives a process with the same data, margins, `T`, `B` and `ρ`.
-/
import LogReg.AuxRankOne

open Real Set Finset Module
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The projection `I - u uᵀ` -/

/-- `P_u x = x - ⟪u, x⟫ u`. -/
noncomputable def projU (u : E) : E →ₗ[ℝ] E where
  toFun x := x - ⟪u, x⟫ • u
  map_add' x y := by
    simp only [inner_add_right, add_smul]; abel
  map_smul' r x := by
    simp only [real_inner_smul_right, smul_sub, smul_smul, RingHom.id_apply]

lemma projU_apply (u x : E) : projU u x = x - ⟪u, x⟫ • u := rfl

section unit

variable {u : E} (hu : ‖u‖ = 1)
include hu

lemma inner_self_unit : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]; norm_num

lemma inner_projU_right (x : E) : ⟪u, projU u x⟫ = 0 := by
  rw [projU_apply, inner_sub_right, real_inner_smul_right, inner_self_unit hu]; ring

lemma inner_projU_left (x : E) : ⟪projU u x, u⟫ = 0 := by
  rw [real_inner_comm]; exact inner_projU_right hu x

lemma projU_self : projU u u = 0 := by
  rw [projU_apply, inner_self_unit hu, one_smul, sub_self]

/-- `⟪x, y⟫ = ⟪P x, P y⟫ + ⟪x, u⟫ ⟪u, y⟫`. -/
lemma inner_split (x y : E) : ⟪x, y⟫ = ⟪projU u x, projU u y⟫ + ⟪x, u⟫ * ⟪u, y⟫ := by
  simp only [projU_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_self_unit hu]
  rw [real_inner_comm u x]
  ring

lemma norm_projU_sq (x : E) : ‖projU u x‖ ^ 2 = ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 := by
  have h := inner_split hu x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x u] at h
  rw [real_inner_comm x u, sq (⟪x, u⟫)]
  linarith

lemma norm_projU_le (x : E) : ‖projU u x‖ ≤ ‖x‖ := by
  have h := norm_projU_sq hu x
  have : ‖projU u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ⟪u, x⟫]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

omit hu in
/-- `⟪v, P_u y⟫ = ⟪v, y⟫` when `⟪v, u⟫ = 0`. -/
lemma inner_projU_of_orth {v : E} (hvu : ⟪v, u⟫ = 0) (y : E) : ⟪v, projU u y⟫ = ⟪v, y⟫ := by
  rw [projU_apply, inner_sub_right, real_inner_smul_right, hvu, mul_zero, sub_zero]

omit hu in
lemma projU_of_orth {v : E} (hvu : ⟪u, v⟫ = 0) : projU u v = v := by
  rw [projU_apply, hvu, zero_smul, sub_zero]

omit hu in
/-- For orthonormal `u, v`: `x = ⟪v, x⟫ v + ⟪u, x⟫ u + P_u P_v x`. -/
lemma decomp_orth {v : E} (huv : ⟪u, v⟫ = 0) (x : E) :
    x = ⟪v, x⟫ • v + ⟪u, x⟫ • u + projU u (projU v x) := by
  simp only [projU_apply, inner_sub_right, real_inner_smul_right, huv, mul_zero, sub_zero]
  abel

end unit

/-! ### The rank drop -/

/-- If `u ∈ V` is a nonzero vector, `dim P_u(V) + 1 ≤ dim V`. -/
lemma finrank_map_projU {V : Submodule ℝ E} [FiniteDimensional ℝ V] {u : E} (hu : ‖u‖ = 1)
    (huV : u ∈ V) : finrank ℝ (V.map (projU u)) + 1 ≤ finrank ℝ V := by
  set f := (projU u).domRestrict V
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at h
  have hker : 1 ≤ finrank ℝ (LinearMap.ker f) := by
    rw [Submodule.one_le_finrank_iff]
    intro hbot
    have hmem : (⟨u, huV⟩ : V) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      exact projU_self hu
    rw [hbot, Submodule.mem_bot] at hmem
    have : u = 0 := congrArg Subtype.val hmem
    rw [this, norm_zero] at hu
    exact zero_ne_one hu
  omega

/-! ### Step 1: restriction to the span of the data -/

namespace AuxProcess

variable {m : ℕ} {μ cl Q Eb : ℝ}

/-- The span `V = span{y_i}` of the data, and its rank `r`. -/
abbrev V (p : AuxProcess E m μ cl Q Eb) : Submodule ℝ E := Submodule.span ℝ (Set.range p.y)

/-- The rank `r = dim span{y_i}`. -/
noncomputable abbrev r (p : AuxProcess E m μ cl Q Eb) : ℕ := finrank ℝ p.V

instance (p : AuxProcess E m μ cl Q Eb) : FiniteDimensional ℝ p.V :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

variable (p : AuxProcess E m μ cl Q Eb)

lemma y_mem_V (i : Fin m) : p.y i ∈ p.V := Submodule.subset_span (Set.mem_range_self i)

lemma inner_starProj (x : E) (i : Fin m) : ⟪p.V.starProjection x, p.y i⟫ = ⟪x, p.y i⟫ := by
  rw [Submodule.inner_starProjection_left_eq_right,
    (Submodule.starProjection_eq_self_iff).2 (p.y_mem_V i)]

lemma starProj_vstar_ne (hm : 0 < m) : p.V.starProjection p.vstar ≠ 0 := by
  intro h
  have := p.margin ⟨0, hm⟩
  rw [← p.inner_starProj p.vstar, h, inner_zero_left] at this
  linarith [p.mu_pos]

/-- Step 1: the process with `x_t`, `e_t` replaced by `P_V x_t`, `P_V e_t`, and `v⋆` by
`P_V v⋆/‖P_V v⋆‖`. -/
noncomputable def restrict (hm : 0 < m) : AuxProcess E m μ cl Q Eb where
  y := p.y
  vstar := ‖p.V.starProjection p.vstar‖⁻¹ • p.V.starProjection p.vstar
  B := p.B
  ρ := p.ρ
  T := p.T
  H := p.H
  x t := p.V.starProjection (p.x t)
  e t := p.V.starProjection (p.e t)
  mu_pos := p.mu_pos
  cl_pos := p.cl_pos
  Q_pos := p.Q_pos
  Eb_nonneg := p.Eb_nonneg
  B_ge := p.B_ge
  rho_nonneg := p.rho_nonneg
  norm_y := p.norm_y
  norm_vstar := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (p.starProj_vstar_ne hm))]
  margin i := by
    have hn := norm_pos_iff.2 (p.starProj_vstar_ne hm)
    have hle : ‖p.V.starProjection p.vstar‖ ≤ 1 :=
      (Submodule.norm_starProjection_apply_le _ _).trans p.norm_vstar.le
    have h1 : ⟪p.V.starProjection p.vstar, p.y i⟫ = ⟪p.vstar, p.y i⟫ := p.inner_starProj _ i
    have h2 := p.margin i
    have hμ := p.mu_pos
    rw [real_inner_smul_left, h1]
    have : 1 ≤ ‖p.V.starProjection p.vstar‖⁻¹ := one_le_inv₀ hn |>.2 hle
    nlinarith
  H_zero := p.H_zero
  H_step := p.H_step
  x_zero := by simp [p.x_zero]
  x_step t ht := by
    simp only [p.inner_starProj]
    rw [p.x_step t ht, map_add, map_add, map_smul, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, (Submodule.starProjection_eq_self_iff).2 (p.y_mem_V i)]
  om_lt i t ht := by simp only [p.inner_starProj]; exact p.om_lt i t ht
  c_ge t ht := by simp only [p.inner_starProj]; exact p.c_ge t ht
  x_le t ht := (Submodule.norm_starProjection_apply_le _ _).trans (p.x_le t ht)
  e_le t ht := (Submodule.norm_starProjection_apply_le _ _).trans (p.e_le t ht)

variable (hm : 0 < m)

@[simp] lemma restrict_y : (p.restrict hm).y = p.y := rfl
@[simp] lemma restrict_T : (p.restrict hm).T = p.T := rfl
@[simp] lemma restrict_B : (p.restrict hm).B = p.B := rfl
@[simp] lemma restrict_rho : (p.restrict hm).ρ = p.ρ := rfl

lemma restrict_r : (p.restrict hm).r = p.r := rfl

lemma restrict_x_mem (t : ℕ) : (p.restrict hm).x t ∈ (p.restrict hm).V :=
  Submodule.starProjection_apply_mem _ _

lemma restrict_vstar_mem : (p.restrict hm).vstar ∈ (p.restrict hm).V :=
  Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

end AuxProcess

end LogReg
