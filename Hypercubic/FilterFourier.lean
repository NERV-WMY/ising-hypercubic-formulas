import Hypercubic.Base

/-!
The outer projection and the Poisson reproducing formula follow from the same
dominated integration lemma. Only open-disk values of the given function occur.
-/

noncomputable section
namespace Hypercubic.FilterProof
open Real MeasureTheory Filter

def mean (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..2 * π, f t) / (2 * π)

def mode (k : ℕ) (t : ℝ) : ℝ := cos (k * t)

def unitPt (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

def radial (M : ℂ → ℂ) (r t : ℝ) : ℝ := (M ((r : ℂ) * unitPt t)).re

lemma norm_unitPt (t : ℝ) : ‖unitPt t‖ = 1 := by
  rw [unitPt, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma norm_radialPt {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖(r : ℂ) * unitPt t‖ = r := by
  rw [norm_mul, norm_unitPt, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

lemma unitPt_pow_re (k : ℕ) (t : ℝ) : (unitPt t ^ k).re = mode k t := by
  rw [unitPt, ← Complex.exp_nat_mul, mode, ← Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 2
  ring

lemma mode_continuous (k : ℕ) : Continuous (mode k) := by unfold mode; fun_prop

lemma mean_one : mean (fun _ => 1) = 1 := by
  rw [mean, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, div_self]
  positivity

lemma mean_mul (c : ℝ) (f : ℝ → ℝ) :
    mean (fun t => c * f t) = c * mean f := by
  rw [mean, mean, intervalIntegral.integral_const_mul, mul_div_assoc]

lemma mean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t + g t) = mean f + mean g := by
  rw [mean, mean, mean, intervalIntegral.integral_add
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), add_div]

lemma mean_sum {s : Finset ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) :
    mean (fun t => ∑ k ∈ s, f k t) = ∑ k ∈ s, mean (f k) := by
  simp only [mean, intervalIntegral.integral_finsetSum
    (fun i (_ : i ∈ s) => (hf i).intervalIntegrable (μ := volume) 0 (2*π)), Finset.sum_div]

lemma mean_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hle : f ≤ g) :
    mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono (by positivity)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hle) (by positivity)

lemma mean_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ mean f :=
  div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun t _ => hf t)) (by positivity)

private lemma mean_int_mode (k : ℤ) :
    mean (fun t => cos ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simpa [hk] using mean_one
  · have hsin : sin ((k : ℝ) * (2 * π)) = 0 := by
      simpa using Real.sin_int_mul_two_pi_sub 0 k
    rw [if_neg hk, mean, intervalIntegral.integral_comp_mul_left Real.cos
      (show (k : ℝ) ≠ 0 by exact_mod_cast hk), integral_cos, hsin]
    simp

lemma mean_mode {k : ℕ} (hk : 0 < k) : mean (mode k) = 0 := by
  unfold mode
  simpa [hk.ne'] using mean_int_mode k

lemma mean_product {k j : ℕ} (hk : 0 < k) :
    mean (fun t => mode k t * mode j t) = if k = j then 1/2 else 0 := by
  have h1 : Continuous (fun t : ℝ => cos ((((k : ℤ) + (j : ℤ) : ℤ) : ℝ) * t)) := by fun_prop
  have h2 : Continuous (fun t : ℝ => cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * t)) := by fun_prop
  have e : (fun t => mode k t * mode j t) = fun t =>
      (1/2 : ℝ) * (cos ((((k : ℤ) + (j : ℤ) : ℤ) : ℝ) * t) +
        cos ((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * t)) := by
    funext t
    simp only [mode, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_mul, sub_mul,
      Real.cos_add, Real.cos_sub]
    ring
  rw [e, mean_mul, mean_add h1 h2, mean_int_mode, mean_int_mode,
    if_neg (show (k : ℤ) + (j : ℤ) ≠ 0 by omega)]
  by_cases hkj : k = j
  · simp [hkj]
  · simp [hkj, show (k : ℤ) - (j : ℤ) ≠ 0 by omega]

variable {M : ℂ → ℂ} {μ : ℕ → ℝ} {r : ℝ}

lemma radial_series (hex : Expansion M μ) (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    HasSum (fun k : ℕ => μ (k+1) * r^(k+1) * mode (k+1) t) ((radial M r t - 1) / 2) := by
  have hs := Complex.hasSum_re (hex ((r : ℂ) * unitPt t) (by rwa [norm_radialPt hr]))
  rw [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re] at hs
  apply hs.congr_fun
  intro k
  rw [mul_pow, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    mul_comm _ (unitPt t ^ _), Complex.re_mul_ofReal, unitPt_pow_re, mul_comm]

private lemma term_bound (hb : ∀ k, |μ k| ≤ 1) (hr : 0 ≤ r) (k : ℕ) (t : ℝ) :
    ‖μ k * r ^ k * mode k t‖ ≤ r ^ k := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr k)]
  calc
    _ ≤ 1 * r^k * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hb k) (pow_nonneg hr k))
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma radial_continuous (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    (hr : 0 ≤ r) (hr' : r < 1) : Continuous (radial M r) := by
  have hs : Summable (fun k : ℕ => r^(k+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr hr')
  have hc := continuous_tsum (f := fun k t => μ (k+1) * r^(k+1) * mode (k+1) t)
    (fun _ => continuous_const.mul (mode_continuous _)) hs
    (fun k t => term_bound hb hr (k+1) t)
  convert (continuous_const (y := (1 : ℝ))).add
    ((continuous_const (y := (2 : ℝ))).mul hc) using 1
  funext t
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [(radial_series hex hr hr' t).tsum_eq]
  ring

/-- Test D an open-disk expansion against any continuous function of the angle. -/
lemma tested_series (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    (hr : 0 ≤ r) (hr' : r < 1) {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun k : ℕ => μ (k+1) * r^(k+1) *
      mean (fun t => mode (k+1) t * g t))
      ((mean (fun t => radial M r t * g t) - mean g) / 2) := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hg.continuousOn
  have hs : Summable (fun k : ℕ => r^(k+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr hr')
  have hc := radial_continuous hex hb hr hr'
  have hd : HasSum
      (fun k : ℕ => ∫ t in (0:ℝ)..2*π, μ (k+1) * r^(k+1) * (mode (k+1) t * g t))
      (∫ t in (0:ℝ)..2*π, (radial M r t * g t - g t) / 2) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => r^(k+1) * C)
      (fun k => (continuous_const.mul ((mode_continuous (k+1)).mul hg)).aestronglyMeasurable)
      ?_ (ae_of_all _ (fun _ _ => hs.mul_right _)) intervalIntegrable_const ?_
    · intro k
      apply ae_of_all
      intro t ht
      rw [← mul_assoc, norm_mul]
      exact mul_le_mul (term_bound hb hr _ _) (hC t (Set.uIoc_subset_uIcc ht))
        (norm_nonneg _) (by positivity)
    · apply ae_of_all
      intro t _
      rw [show (radial M r t * g t - g t) / 2 = (radial M r t - 1) / 2 * g t by ring]
      exact ((radial_series hex hr hr' t).mul_right (g t)).congr_fun
        (fun _ => (mul_assoc _ _ _).symm)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (f := fun t => radial M r t * g t) ((hc.mul hg).intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at hd
  have hd' := hd.div_const (2 * π)
  unfold mean
  rw [← sub_div, div_right_comm]
  exact hd'.congr_fun (fun k => by rw [intervalIntegral.integral_const_mul, mul_div_assoc])

lemma mean_radial (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    (hr : 0 ≤ r) (hr' : r < 1) : mean (radial M r) = 1 := by
  have hd := tested_series hex hb hr hr' (continuous_const (y := (1 : ℝ)))
  simp only [mul_one, mean_one, mean_mode (Nat.succ_pos _), mul_zero] at hd
  linarith [hd.unique hasSum_zero]

lemma mean_mode_radial (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    (hr : 0 ≤ r) (hr' : r < 1) {j : ℕ} (hj : 0 < j) :
    mean (fun t => mode j t * radial M r t) = μ j * r^j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hd := tested_series hex hb hr hr' (mode_continuous (j+1))
  simp only [mean_product (Nat.succ_pos _), Nat.succ.injEq, mean_mode hj] at hd
  have he := hd.unique ((hasSum_ite_eq j (μ (j+1) * r^(j+1) * (1/2))).congr_fun
    (fun k => by by_cases hkj : k = j <;> simp [hkj]))
  rw [show (fun t => mode (j+1) t * radial M r t) =
    fun t => radial M r t * mode (j+1) t by funext; ring]
  simp only [Nat.succ_eq_add_one]
  linarith

/-- The finite Fourier projection. Coefficients of the testing polynomial
can depend on the chosen radius and need no sign restriction. -/
lemma mean_polynomial (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    mean (fun t => (c + 2 * ∑ k ∈ Finset.Ico 1 n, u k * mode k t) * radial M r t) =
      c + 2 * ∑ k ∈ Finset.Ico 1 n, u k * (μ k * r^k) := by
  have hc := radial_continuous hex hb hr hr'
  have hterm (k : ℕ) : Continuous (fun t => u k * (mode k t * radial M r t)) :=
    continuous_const.mul ((mode_continuous k).mul hc)
  simp only [add_mul, mul_assoc, Finset.sum_mul]
  rw [mean_add (f := fun t => c * radial M r t)
    (g := fun t => 2 * ∑ k ∈ Finset.Ico 1 n, u k * (mode k t * radial M r t))
    (continuous_const.mul hc)
    (continuous_const.mul (continuous_finsetSum _ (fun k _ => hterm k))), mean_mul,
    mean_radial hex hb hr hr', mul_one, mean_mul, mean_sum hterm]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [mean_mul, mean_mode_radial hex hb hr hr' (Finset.mem_Ico.mp hk).1]

lemma outer_eq (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) : outer n M = B n μ := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < radius n := by
    unfold radius
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hr' : radius n < 1 := by unfold radius; exact sub_lt_self _ (by positivity)
  change mean (fun t => (1 + 2 * ∑ k ∈ Finset.Ico 1 n,
    h n k * (radius n ^ k)⁻¹ * mode k t) * radial M (radius n) t) = B n μ
  rw [mean_polynomial hex hb hr.le hr' n 1 (fun k => h n k * (radius n ^ k)⁻¹), B]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  have hpow := (pow_pos hr k).ne'
  field_simp

def cayley (z : ℂ) : ℂ := (1 + z) / (1 - z)

private lemma ratio_identity {E : Type} [Field E] [CharZero E] {z : E} (hn : 1 - z ≠ 0) :
    ((1 + z) / (1 - z) - 1) / 2 = (1 - z)⁻¹ * z := by
  rw [← one_div]
  field_simp
  ring

lemma cayley_expansion : Expansion cayley (fun _ => 1) := by
  intro z hz
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h, norm_one] at hz
    exact (lt_irrefl _ hz))
  have hs : HasSum (fun n : ℕ => z^n * z) ((1-z)⁻¹ * z) :=
    (hasSum_geometric_of_norm_lt_one (ξ := z) hz).mul_right z
  simp only [← pow_succ] at hs
  simp only [Complex.ofReal_one, one_mul, cayley]
  rw [ratio_identity hn]
  exact hs

lemma cayley_radial {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    radial cayley a t = (1 - a^2) / Complex.normSq (1 - (a : ℂ) * unitPt t) := by
  let z := (a : ℂ) * unitPt t
  have hs : z.re * z.re + z.im * z.im = a^2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_radialPt ha]
  change ((1 + z) / (1 - z)).re = (1 - a^2) / Complex.normSq (1 - z)
  rw [Complex.div_re, ← add_div, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  congr 1
  linarith

lemma poisson_reproduce (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    (hr : 0 ≤ r) (hr' : r < 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    mean (fun t => radial cayley a t * radial M r t) = (M ↑(a*r)).re := by
  have hd := tested_series cayley_expansion (by simp) ha ha'
    (radial_continuous hex hb hr hr')
  simp only [one_mul, mean_mode_radial hex hb hr hr' (Nat.succ_pos _),
    mean_radial hex hb hr hr'] at hd
  have hprod := mul_lt_one_of_nonneg_of_lt_one_left ha ha' hr'.le
  have hs := radial_series hex (mul_nonneg ha hr) hprod 0
  simp only [mode, mul_zero, Real.cos_zero, mul_one, radial, unitPt,
    Complex.ofReal_zero, Complex.exp_zero] at hs
  have he := hd.unique (hs.congr_fun (fun k => by rw [mul_pow]; simp only [Nat.succ_eq_add_one]; ring))
  linarith

end Hypercubic.FilterProof
