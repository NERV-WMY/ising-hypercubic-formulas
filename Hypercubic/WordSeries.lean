import Hypercubic.WordCore
import Hypercubic.PolynomialSeries
import Hypercubic.Field

/-! Repeatedly extracting one power of the activity gives the explicit
finite sum over sequences of sites. We work on the physical torus. -/

noncomputable section
namespace Hypercubic.Words
open Finset Locality Filter
open scoped Topology
variable {D N : ℕ} [NeZero N] {q : ℝ}

def num (q : ℝ) (A : Bias D N) (z : ℂ) : ℂ :=
  ∑ σ : Config D N, (test A (q^2)⁻¹ σ : ℂ) * ((weight q σ : ℂ) * mono z σ)

/-- Iterate the weighted sum on the numerator and normalize by the original
polynomial. The denominator is independent of the bias. -/
def series (q : ℝ) : ℕ → Bias D N → ℂ → ℂ
  | 0, A, z => num q A z / phi D N q z
  | k+1, A, z => ∑ x, ((-(q^2)^D * (1 - (A x).eval (q^2)⁻¹) : ℝ) : ℂ) *
      series q k (update A x) z

lemma series_mark (D N : ℕ) [NeZero N] (q : ℝ) :
    series q 0 (mark D N) = mag D N q := by
  funext z
  simp only [series, num, test_mark, mag, marked]

lemma num_zero (q : ℝ) (A : Bias D N) : num q A 0 = 1 := by
  unfold num
  rw [Fintype.sum_eq_single (fun _ => false)]
  · simp [test, weight, bond, mono]
  · intro σ hσ
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hσ
    have hz : mono 0 σ = 0 := Finset.prod_eq_zero (mem_univ v) (by simpa using hv)
    rw [hz, mul_zero, mul_zero]

lemma sum_flip (hN : 3 ≤ N) (hq : 0 < q) (A : Bias D N) (x : Site D N) (z : ℂ) :
    (∑ σ : Config D N, ((if σ x then test (before A x) (q^2)⁻¹ σ else 0 : ℝ) : ℂ) *
        ((weight q σ : ℂ) * mono z σ)) = z * (((q^2)^D:ℝ) : ℂ) * num q (update A x) z := by
  let e := (flip_inv x).toPerm _
  rw [← Equiv.sum_comp e, num, Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  change ((if flipSite x σ x then test (before A x) (q^2)⁻¹ (flipSite x σ) else 0 : ℝ) : ℂ) *
      ((weight q (flipSite x σ) : ℂ) * mono z (flipSite x σ)) = _
  cases hx : σ x
  · rw [flip_same, hx, Bool.not_false, if_pos rfl, flip_mono σ x z hx, ← mul_assoc,
      ← Complex.ofReal_mul, flip_identity hN hq A x σ hx]
    push_cast
    ring
  · simp [hx, test_update_zero A x _ σ hx]

lemma num_step (hN : 3 ≤ N) (hq : 0 < q) (A : Bias D N) (z : ℂ) :
    num q A z = phi D N q z + z * ∑ x, ((-(q^2)^D *
      (1 - (A x).eval (q^2)⁻¹) : ℝ) : ℂ) * num q (update A x) z := by
  unfold num
  simp_rw [telescope A, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum,
    Complex.ofReal_mul, sub_mul, one_mul, sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := (univ : Finset (Config D N))) (t := (univ : Finset (Site D N)))]
  change phi D N q z - _ = _
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, sum_flip hN hq]
  unfold num
  push_cast
  ring

lemma series_zero (q : ℝ) (k : ℕ) (A : Bias D N) :
    series q k A 0 = (((-(q^2)^D)^k * (paths k A).eval (q^2)⁻¹ : ℝ) : ℂ) := by
  induction k generalizing A with
  | zero => simp [series, paths, num_zero, phi_zero]
  | succ k ih =>
    rw [series, paths, Polynomial.eval_finsetSum, Finset.mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ih, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, pow_succ]
    push_cast
    ring

lemma series_diff (q : ℝ) (k : ℕ) (A : Bias D N) :
    DifferentiableAt ℂ (series q k A) 0 := by
  induction k generalizing A with
  | zero =>
    change DifferentiableAt ℂ (fun z => num q A z / phi D N q z) 0
    apply DifferentiableAt.div _ _ (by rw [phi_zero]; exact one_ne_zero)
    · unfold num
      simp_rw [mono_eq_pow]
      fun_prop
    · change DifferentiableAt ℂ (fun z => phi D N q z) 0
      simp_rw [← eval_Q]
      fun_prop
  | succ k ih =>
    simp only [series]
    apply DifferentiableAt.fun_sum
    exact fun x _ => (ih (update A x)).const_mul _

lemma series_step (hN : 3 ≤ N) (hq : 0 < q) (hu : q ≤ 1)
    (k : ℕ) (A : Bias D N) {z : ℂ} (hz : ‖z‖ < 1) :
    series q k A z = series q k A 0 + z * series q (k+1) A z := by
  induction k generalizing A with
  | zero =>
    rw [series, num_step hN hq, add_div, div_self (phi_ne (D := D) N hq.le hu hz),
      mul_div_assoc, Finset.sum_div, series, num_zero, phi_zero, div_one, series]
    simp only [series, mul_div_assoc]
  | succ k ih =>
    rw [series, series, series, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [ih]
    ring

lemma dslope_series (hN : 3 ≤ N) (hq : 0 < q) (hu : q ≤ 1)
    (k : ℕ) (A : Bias D N) :
    dslope (series q k A) 0 =ᶠ[𝓝 0] series q (k+1) A := by
  have he : series q k A =ᶠ[𝓝 (0:ℂ)]
      (fun z => series q k A 0 + z * series q (k+1) A z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    exact series_step hN hq hu k A (by simpa [Metric.mem_ball] using hz)
  filter_upwards [he] with z hz
  by_cases h : z = 0
  · subst z
    have hd := (((hasDerivAt_id (0 : ℂ)).mul
      (series_diff q (k+1) A).hasDerivAt).const_add (series q k A 0)).congr_of_eventuallyEq he
    rw [dslope_same, hd.deriv]
    simp
  · rw [dslope_of_ne _ h]
    simp [slope, hz, h]

lemma coeff_series (hN : 3 ≤ N) (hq : 0 < q) (hu : q ≤ 1)
    (A : Bias D N) (j k : ℕ) {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (series q j A) p 0) :
    p.coeff k = series q (j+k) A 0 := by
  induction k generalizing j p with
  | zero =>
    exact hp.coeff_zero 1
  | succ k ih =>
    have he := hp.has_fpower_series_dslope_fslope.congr (dslope_series hN hq hu j A)
    rw [← FormalMultilinearSeries.coeff_fslope, ih (j+1) he,
        show j+1+k=j+(k+1) by omega]

/-- Each nonzero Taylor order is a finite polynomial in the inverse squared
weight times a specified monomial. This is valid before taking any limit. -/
theorem moment_paths (hN : 3 ≤ N) (hq : 0 < q) (hu : q ≤ 1)
    {μ : ℕ → ℝ} (he : Expansion (mag D N q) μ) (k : ℕ) (hk : 1 ≤ k) :
    2 * μ k = (-(q^2)^D)^k * (paths k (mark D N)).eval (q^2)⁻¹ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun j : ℕ => (Coefficient.full μ j : ℂ))
  have hp : HasFPowerSeriesAt (series q 0 (mark D N)) p 0 := by
    rw [series_mark, hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    simpa [p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      using Coefficient.full_series he hz'
  have h := coeff_series hN hq hu _ 0 k hp
  rw [zero_add, series_zero, FormalMultilinearSeries.coeff_ofScalars, Coefficient.full,
      if_neg (by omega), Complex.ofReal_inj] at h
  exact h

end Hypercubic.Words
