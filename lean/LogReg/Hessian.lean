/-
Lemma 1 (F4), last claim: `∇²F(w) ⪯ (λ + G(w)) I`.

It is stated along lines, which is what the matrix inequality means: for all `w`, `h` and
`t`, the function `φ(s) = F(w + s h)` has second derivative
`φ''(t) = (1/n) Σ ℓ''(⟪z_i, w + t h⟫) ⟪z_i, h⟫² + λ‖h‖² ≤ (λ + G(w + t h)) ‖h‖²`.

* `F_line`: `F(w + s h)` as a function of one variable.
* `hasDerivAt_F_line`, `hasDerivAt_Fd1`: the first and second derivatives.
* `Fd2_le`: the bound, using `ℓ'' = s(1 - s) ≤ s` and `⟪z_i, h⟫² ≤ ‖h‖²`.
* `hessian_le`: the bound for `deriv (deriv φ)`.
-/
import LogReg.Lemma6

open Real Set Finset
open scoped RealInnerProductSpace

namespace LogReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} (z : Fin n → E)

/-- `φ'(s)` for `φ(s) = F(w + s h)`. -/
noncomputable def Fd1 (lam : ℝ) (w h : E) (s : ℝ) : ℝ :=
  (1 / n : ℝ) * ∑ i, (-sig (⟪z i, w⟫ + s * ⟪z i, h⟫)) * ⟪z i, h⟫ +
    lam / 2 * (2 * ⟪w, h⟫ + 2 * s * ‖h‖ ^ 2)

/-- `φ''(s)` for `φ(s) = F(w + s h)`. -/
noncomputable def Fd2 (lam : ℝ) (w h : E) (s : ℝ) : ℝ :=
  (1 / n : ℝ) * ∑ i, sig (⟪z i, w⟫ + s * ⟪z i, h⟫) * (1 - sig (⟪z i, w⟫ + s * ⟪z i, h⟫)) *
    ⟪z i, h⟫ ^ 2 + lam * ‖h‖ ^ 2

lemma F_line (lam : ℝ) (w h : E) :
    (fun s : ℝ => F z lam (w + s • h)) = fun s =>
      (1 / n : ℝ) * ∑ i, ell (⟪z i, w⟫ + s * ⟪z i, h⟫) +
        lam / 2 * (‖w‖ ^ 2 + 2 * ⟪w, h⟫ * s + s ^ 2 * ‖h‖ ^ 2) := by
  funext s
  have hn : ‖w + s • h‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, h⟫ * s + s ^ 2 * ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hi : ∀ i, ⟪z i, w + s • h⟫ = ⟪z i, w⟫ + s * ⟪z i, h⟫ := fun i => by
    rw [inner_add_right, inner_smul_right]
  unfold F
  simp only [hi, hn]

lemma hasDerivAt_ell_line (a b s : ℝ) :
    HasDerivAt (fun s => ell (a + s * b)) (-sig (a + s * b) * b) s := by
  have h1 : HasDerivAt (fun s : ℝ => a + s * b) b s := by
    simpa using ((hasDerivAt_id' s).mul_const b).const_add a
  have h := (hasDerivAt_ell (a + s * b)).comp s h1
  exact h

lemma hasDerivAt_sig_line (a b s : ℝ) :
    HasDerivAt (fun s => -sig (a + s * b) * b)
      (sig (a + s * b) * (1 - sig (a + s * b)) * b ^ 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => a + s * b) b s := by
    simpa using ((hasDerivAt_id' s).mul_const b).const_add a
  have h2 := ((hasDerivAt_neg_sig (a + s * b)).comp s h1).mul_const b
  exact h2.congr_deriv (by ring)

/-- `φ'(s) = Fd1`. -/
theorem hasDerivAt_F_line (lam : ℝ) (w h : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => F z lam (w + s • h)) (Fd1 z lam w h s) s := by
  rw [F_line]
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_ell_line ⟪z i, w⟫ ⟪z i, h⟫ s).const_mul (1 / n : ℝ)
  have hq : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 + 2 * ⟪w, h⟫ * s + s ^ 2 * ‖h‖ ^ 2)
      (2 * ⟪w, h⟫ + 2 * s * ‖h‖ ^ 2) s :=
    ((((hasDerivAt_id' s).const_mul (2 * ⟪w, h⟫)).const_add (‖w‖ ^ 2)).add
      ((hasDerivAt_pow 2 s).mul_const (‖h‖ ^ 2))).congr_deriv (by norm_num)
  exact hsum.add (hq.const_mul (lam / 2))

/-- `φ''(s) = Fd2`. -/
theorem hasDerivAt_Fd1 (lam : ℝ) (w h : E) (s : ℝ) :
    HasDerivAt (Fd1 z lam w h) (Fd2 z lam w h s) s := by
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_sig_line ⟪z i, w⟫ ⟪z i, h⟫ s).const_mul (1 / n : ℝ)
  have hq : HasDerivAt (fun s : ℝ => 2 * ⟪w, h⟫ + 2 * s * ‖h‖ ^ 2) (2 * ‖h‖ ^ 2) s :=
    ((((hasDerivAt_id' s).const_mul 2).mul_const (‖h‖ ^ 2)).const_add
      (2 * ⟪w, h⟫)).congr_deriv (by ring)
  unfold Fd1
  exact (hsum.add (hq.const_mul (lam / 2))).congr_deriv (by unfold Fd2; ring)

/-- **The Hessian bound of (F4)** along lines: `φ''(t) ≤ (λ + G(w + t h)) ‖h‖²`. -/
theorem Fd2_le (hz : ∀ i, ‖z i‖ ≤ 1) (lam : ℝ) (w h : E) (t : ℝ) :
    Fd2 z lam w h t ≤ (lam + G z (w + t • h)) * ‖h‖ ^ 2 := by
  have hm : ∀ i, ⟪z i, w + t • h⟫ = ⟪z i, w⟫ + t * ⟪z i, h⟫ := fun i => by
    rw [inner_add_right, inner_smul_right]
  have hterm : ∀ i, sig (⟪z i, w⟫ + t * ⟪z i, h⟫) * (1 - sig (⟪z i, w⟫ + t * ⟪z i, h⟫)) *
      ⟪z i, h⟫ ^ 2 ≤ sig ⟪z i, w + t • h⟫ * ‖h‖ ^ 2 := by
    intro i
    rw [hm]
    set m := ⟪z i, w⟫ + t * ⟪z i, h⟫
    have hb : ⟪z i, h⟫ ^ 2 ≤ ‖h‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (z i) h
      have h2 : ‖z i‖ * ‖h‖ ≤ ‖h‖ := by
        have := mul_le_mul_of_nonneg_right (hz i) (norm_nonneg h); linarith
      have h3 : |⟪z i, h⟫| ≤ ‖h‖ := h1.trans h2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    calc sig m * (1 - sig m) * ⟪z i, h⟫ ^ 2 ≤ sig m * (1 - sig m) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hb (ell_dd_nonneg m)
      _ ≤ sig m * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (ell_dd_le m) (sq_nonneg _)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.sum_mul] at hsum
  have hn : (0 : ℝ) ≤ 1 / n := by positivity
  have := mul_le_mul_of_nonneg_left hsum hn
  unfold Fd2 G
  nlinarith

/-- **Lemma 1 (F4), `∇²F ⪯ (λ + G) I`.** For all `w`, `h` and `t`, the function
`φ(s) = F(w + s h)` is twice differentiable and `φ''(t) ≤ (λ + G(w + t h)) ‖h‖²`. -/
theorem hessian_le (hz : ∀ i, ‖z i‖ ≤ 1) (lam : ℝ) (w h : E) (t : ℝ) :
    deriv (deriv fun s : ℝ => F z lam (w + s • h)) t ≤ (lam + G z (w + t • h)) * ‖h‖ ^ 2 := by
  have h1 : deriv (fun s : ℝ => F z lam (w + s • h)) = Fd1 z lam w h :=
    funext fun s => (hasDerivAt_F_line z lam w h s).deriv
  rw [h1, (hasDerivAt_Fd1 z lam w h t).deriv]
  exact Fd2_le z hz lam w h t

end LogReg
