/-
Scalar facts about the logistic weight `s(m) = 1/(1+e^m)` and the logistic loss
`ℓ(m) = log(1+e^{-m})`: Lemma 1 (F2)–(F4) of the paper, and the second-order
Taylor bounds used in Lemma 6.
-/
import Mathlib

open Real Set

namespace LogReg

/-- The logistic weight `s(m) = 1 / (1 + e^m)`. -/
noncomputable def sig (m : ℝ) : ℝ := (1 + exp m)⁻¹

/-- The logistic loss `ℓ(m) = log (1 + e^{-m})`. -/
noncomputable def ell (m : ℝ) : ℝ := log (1 + exp (-m))

/-- `s'(m) = -s(m)(1 - s(m))`. -/
noncomputable def sigd (m : ℝ) : ℝ := -(sig m * (1 - sig m))

/-- `s''(m) = s(m)(1 - s(m))(1 - 2 s(m))`. -/
noncomputable def sigdd (m : ℝ) : ℝ := sig m * (1 - sig m) * (1 - 2 * sig m)

lemma one_add_exp_pos (m : ℝ) : 0 < 1 + exp m := by positivity

lemma sig_pos (m : ℝ) : 0 < sig m := by unfold sig; positivity

lemma sig_lt_one (m : ℝ) : sig m < 1 := by
  unfold sig
  rw [inv_lt_one₀ (one_add_exp_pos m)]
  linarith [exp_pos m]

lemma sig_le_one (m : ℝ) : sig m ≤ 1 := (sig_lt_one m).le

lemma one_sub_sig (m : ℝ) : 1 - sig m = exp m * sig m := by
  unfold sig
  have h := (one_add_exp_pos m).ne'
  field_simp
  ring

/-- `s(m) ≤ e^{-m}` (part of (F2)). -/
lemma sig_le_exp_neg (m : ℝ) : sig m ≤ exp (-m) := by
  unfold sig
  rw [exp_neg]
  exact inv_anti₀ (exp_pos m) (by linarith [exp_pos m])

/-- Equivalent form: `m ≤ log (1 / s(m))`. -/
lemma le_log_inv_sig (m : ℝ) : m ≤ log (sig m)⁻¹ := by
  have h1 := sig_le_exp_neg m
  have h2 : (exp (-m))⁻¹ ≤ (sig m)⁻¹ := inv_anti₀ (sig_pos m) h1
  rw [← exp_neg, neg_neg] at h2
  calc m = log (exp m) := (log_exp m).symm
    _ ≤ log (sig m)⁻¹ := log_le_log (exp_pos m) h2

lemma sig_anti : Antitone sig := by
  intro a b hab
  unfold sig
  exact inv_anti₀ (one_add_exp_pos a) (by linarith [exp_le_exp.2 hab])

lemma sig_zero : sig 0 = 1 / 2 := by unfold sig; norm_num

lemma pos_of_sig_lt_half {m : ℝ} (h : sig m < 1 / 2) : 0 < m := by
  by_contra hm
  push Not at hm
  have := sig_anti hm
  rw [sig_zero] at this
  linarith

/-- (F2): `s(m - δ) ≤ e^δ s(m)` for `δ ≥ 0`. -/
lemma sig_sub_le (m : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : sig (m - δ) ≤ exp δ * sig m := by
  unfold sig
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (one_add_exp_pos _) (one_add_exp_pos _)]
  have h : exp δ * (1 + exp (m - δ)) = exp δ + exp m := by
    rw [mul_add, mul_one, ← exp_add]; ring_nf
  rw [h]
  linarith [one_le_exp hδ]

/-- (F3): `s((1-ρ)m) ≤ s(m)^{1-ρ}` for `0 ≤ ρ ≤ 1`. -/
lemma sig_shrink_le (m : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    sig ((1 - ρ) * m) ≤ sig m ^ (1 - ρ) := by
  unfold sig
  rw [inv_rpow (one_add_exp_pos m).le]
  apply inv_anti₀ (by positivity)
  have := rpow_add_le_add_rpow (p := 1 - ρ) zero_le_one (exp_pos m).le
    (by linarith) (by linarith)
  rw [one_rpow, ← exp_mul] at this
  rw [mul_comm]
  exact this

/-! ### Derivatives -/

lemma hasDerivAt_sig (m : ℝ) : HasDerivAt sig (sigd m) m := by
  have h := ((hasDerivAt_exp m).const_add 1).inv (one_add_exp_pos m).ne'
  have e : sig = fun x => (1 + exp x)⁻¹ := rfl
  rw [e]
  convert h using 1
  unfold sigd
  rw [one_sub_sig]
  unfold sig
  have := (one_add_exp_pos m).ne'
  field_simp

lemma hasDerivAt_sigd (m : ℝ) : HasDerivAt sigd (sigdd m) m := by
  have h1 := hasDerivAt_sig m
  have h2 := (h1.const_sub 1)
  have h3 := (h1.mul h2).neg
  have e : sigd = fun x => -(sig x * (1 - sig x)) := rfl
  rw [e]
  convert h3 using 1
  unfold sigdd sigd
  ring

lemma hasDerivAt_ell (m : ℝ) : HasDerivAt ell (-sig m) m := by
  have hpos : 0 < 1 + exp (-m) := by positivity
  have h := (((hasDerivAt_neg m).exp).const_add 1).log hpos.ne'
  have e : ell = fun x => log (1 + exp (-x)) := rfl
  rw [e]
  convert h using 1
  unfold sig
  rw [exp_neg]
  have := exp_pos m
  field_simp
  ring

lemma hasDerivAt_neg_sig (m : ℝ) : HasDerivAt (fun x => -sig x) (sig m * (1 - sig m)) m := by
  convert (hasDerivAt_sig m).neg using 1
  unfold sigd; ring

/-- (F4): `|s''| ≤ s`. -/
lemma abs_sigdd_le (m : ℝ) : |sigdd m| ≤ sig m := by
  unfold sigdd
  have h0 := sig_pos m
  have h1 := sig_lt_one m
  rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by linarith : (0:ℝ) < 1 - sig m)]
  have : |1 - 2 * sig m| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc sig m * (1 - sig m) * |1 - 2 * sig m| ≤ sig m * 1 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h0.le) this (abs_nonneg _)
        positivity
    _ = sig m := by ring

/-- (F4): `ℓ'' = s(1-s) ≤ s`. -/
lemma ell_dd_le (m : ℝ) : sig m * (1 - sig m) ≤ sig m := by
  have h0 := sig_pos m
  nlinarith

lemma ell_dd_nonneg (m : ℝ) : 0 ≤ sig m * (1 - sig m) := by
  have h0 := sig_pos m
  have h1 := sig_lt_one m
  nlinarith

/-! ### Second-order Taylor bounds -/

/-- Second-order Taylor upper bound: if `f'' ≤ M` between `a` and `b`, then
`f b ≤ f a + f'(a)(b-a) + M(b-a)²/2`. -/
lemma taylor2_le {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) {a b M : ℝ}
    (hM : ∀ u ∈ uIcc a b, f'' u ≤ M) :
    f b ≤ f a + f' a * (b - a) + M / 2 * (b - a) ^ 2 := by
  set g : ℝ → ℝ := fun t => f a + f' a * (t - a) + M / 2 * (t - a) ^ 2 - f t with hg
  set h : ℝ → ℝ := fun t => f' a + M * (t - a) - f' t with hh
  have hgd : ∀ t, HasDerivAt g (h t) t := by
    intro t
    have := ((((hasDerivAt_id t).sub_const a).const_mul (f' a)).const_add (f a)).add
      ((((hasDerivAt_id t).sub_const a).pow 2).const_mul (M / 2))
    have := this.sub (hf t)
    convert this using 1
    · funext x; simp [hg]
    · simp [hh]; ring
  have hhd : ∀ t, HasDerivAt h (M - f'' t) t := by
    intro t
    have := ((((hasDerivAt_id t).sub_const a).const_mul M).const_add (f' a)).sub (hf' t)
    convert this using 1
    · funext x; simp [hh]
    · simp
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hgd t).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt
  have ga : g a = 0 := by simp [hg]
  have ha : h a = 0 := by simp [hh]
  suffices 0 ≤ g b by simp only [hg] at this; linarith
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hM
    have hmono : MonotoneOn h (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hhc.continuousOn
        (fun x _ => (hhd x).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      linarith [hM x (Ioo_subset_Icc_self hx)]
    have hgmono : MonotoneOn g (Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hgc.continuousOn
        (fun x _ => (hgd x).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      have := hmono (left_mem_Icc.2 hab) (Ioo_subset_Icc_self hx) hx.1.le
      linarith
    have := hgmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    linarith
  · rw [uIcc_of_ge hab] at hM
    have hmono : MonotoneOn h (Icc b a) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b a) hhc.continuousOn
        (fun x _ => (hhd x).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      linarith [hM x (Ioo_subset_Icc_self hx)]
    have hganti : AntitoneOn g (Icc b a) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b a) hgc.continuousOn
        (fun x _ => (hgd x).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      have := hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.2 hab) hx.2.le
      linarith
    have := hganti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    linarith

/-- Second-order Taylor lower bound: if `M ≤ f''` between `a` and `b`, then
`f a + f'(a)(b-a) + M(b-a)²/2 ≤ f b`. -/
lemma taylor2_ge {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) {a b M : ℝ}
    (hM : ∀ u ∈ uIcc a b, M ≤ f'' u) :
    f a + f' a * (b - a) + M / 2 * (b - a) ^ 2 ≤ f b := by
  have := taylor2_le (f := fun x => -f x) (f' := fun x => -f' x) (f'' := fun x => -f'' x)
    (fun x => (hf x).neg) (fun x => (hf' x).neg) (M := -M) (a := a) (b := b)
    (fun u hu => by linarith [hM u hu])
  linarith

/-- Taylor bound for `s` used in (6) of the paper:
for `|ε| ≤ 1`, `s(m+ε) ≤ s(m) - s(m)(1-s(m))ε + (e/2) s(m) ε²`. -/
lemma sig_taylor (m : ℝ) {ε : ℝ} (hε : |ε| ≤ 1) :
    sig (m + ε) ≤ sig m - sig m * (1 - sig m) * ε + exp 1 / 2 * sig m * ε ^ 2 := by
  have key := taylor2_le (f := sig) (f' := sigd) (f'' := sigdd) hasDerivAt_sig hasDerivAt_sigd
    (a := m) (b := m + ε) (M := exp 1 * sig m) ?_
  · unfold sigd at key
    have : m + ε - m = ε := by ring
    rw [this] at key
    linarith
  intro u hu
  have h1 : sigdd u ≤ sig u := (le_abs_self _).trans (abs_sigdd_le u)
  refine h1.trans ?_
  rcases le_total m u with hmu | hmu
  · calc sig u ≤ sig m := sig_anti hmu
      _ ≤ exp 1 * sig m := le_mul_of_one_le_left (sig_pos m).le (one_le_exp zero_le_one)
  · -- u ≥ m - 1
    have hu' : m - 1 ≤ u := by
      rcases le_total m (m + ε) with h | h
      · rw [uIcc_of_le h] at hu; linarith [hu.1]
      · rw [uIcc_of_ge h] at hu
        have := (abs_le.1 hε).1
        linarith [hu.1]
    have : u = m - (m - u) := by ring
    rw [this]
    calc sig (m - (m - u)) ≤ exp (m - u) * sig m := sig_sub_le m (by linarith)
      _ ≤ exp 1 * sig m := by
        apply mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (sig_pos m).le

/-- Taylor upper bound for `ℓ`: if `s ≤ M` between `m` and `m+δ`, then
`ℓ(m+δ) ≤ ℓ(m) - s(m) δ + M δ²/2`. -/
lemma ell_taylor_le (m δ : ℝ) {M : ℝ} (hM : ∀ u ∈ uIcc m (m + δ), sig u ≤ M) :
    ell (m + δ) ≤ ell m - sig m * δ + M / 2 * δ ^ 2 := by
  have key := taylor2_le (f := ell) (f' := fun x => -sig x) (f'' := fun x => sig x * (1 - sig x))
    hasDerivAt_ell hasDerivAt_neg_sig (a := m) (b := m + δ) (M := M)
    (fun u hu => (ell_dd_le u).trans (hM u hu))
  have : m + δ - m = δ := by ring
  rw [this] at key
  linarith

/-- Convexity of `ℓ`: `ℓ(m) - s(m) δ ≤ ℓ(m+δ)`. -/
lemma ell_tangent_le (m δ : ℝ) : ell m - sig m * δ ≤ ell (m + δ) := by
  have key := taylor2_ge (f := ell) (f' := fun x => -sig x) (f'' := fun x => sig x * (1 - sig x))
    hasDerivAt_ell hasDerivAt_neg_sig (a := m) (b := m + δ) (M := 0)
    (fun u _ => ell_dd_nonneg u)
  have : m + δ - m = δ := by ring
  rw [this] at key
  linarith

lemma ell_pos (m : ℝ) : 0 < ell m := by
  unfold ell
  apply log_pos
  linarith [exp_pos (-m)]

lemma continuous_ell : Continuous ell := by
  unfold ell
  exact (continuous_const.add (continuous_neg.rexp)).log fun x => (by positivity : (0:ℝ) < 1 + exp (-x)).ne'

lemma continuous_sig : Continuous sig :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_sig t).continuousAt

end LogReg
