import Hypercubic.Roots

/-! Power series of the marked quotient and the normalized real logarithm. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic.Spectrum
open Finset Complex
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N] {q : ℝ} (s : Spectrum D N q)

private lemma conj_mag (z : ℂ) : conj (mag D N q z) = mag D N q (conj z) := by
  simp [mag, marked, phi, mono, apply_ite]

private lemma complex_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => ((∑ i, s.f i ^ (k+1)) / (N:ℂ)^D) * z^(k+1))
      ((mag D N q z - 1) / 2) := by
  rw [s.geom z hz]
  have step (i : Fin s.n) : HasSum (fun k : ℕ => s.f i ^ (k+1) * z^(k+1))
      (s.f i * z / (1 - s.f i * z)) := by
    rw [div_eq_mul_inv]
    refine ((hasSum_geometric_of_norm_lt_one (s.lt hz i)).mul_left _).congr_fun ?_
    intro k
    rw [← mul_pow, pow_succ']
  refine ((hasSum_sum (s := univ) (fun i _ => step i)).div_const _).congr_fun ?_
  intro k
  simp only [sum_mul, div_mul_eq_mul_div]

theorem expansion : Expansion (mag D N q) s.moments := by
  intro z hz
  have h₁ := s.complex_series hz
  have h₂ := (s.complex_series (z := conj z) (by simpa using hz)).map conjCLE conjCLE.continuous
  simp only [Function.comp_def, conjCLE_apply, map_mul, map_div₀, map_pow, map_natCast,
    map_sub, conj_mag, starRingEnd_self_apply, map_one, map_ofNat] at h₂
  have h := (h₁.add h₂).div_const (2:ℂ)
  rw [add_self_div_two] at h
  refine h.congr_fun ?_
  intro k
  rw [← add_mul, ← add_div, Complex.add_conj, Complex.re_sum]
  simp only [moments, ofReal_div, ofReal_natCast, ofReal_pow, ofReal_mul, ofReal_ofNat]
  ring

private lemma disk_estimate (x : ℂ) (hx : ‖x‖ < 1) :
    -(1:ℝ)/2 ≤ (x/(1-x)).re := by
  have hn : 1-x ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e, norm_one] at hx; exact lt_irrefl _ hx)
  have hp := normSq_pos.mpr hn
  have hb : normSq x < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg x]
  rw [div_re, ← add_div, le_div_iff₀ hp]
  simp only [normSq_apply, sub_re, sub_im, one_re, one_im] at hb ⊢
  linarith

theorem nonneg (s : Spectrum D N q) (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ (mag D N q z).re := by
  have hN := NeZero.pos N
  have he := congrArg Complex.re (s.geom z hz)
  rw [← ofReal_natCast, ← ofReal_pow, div_ofReal_re, re_sum, div_ofNat_re, sub_re, one_re] at he
  have he' := (eq_div_iff (show (N:ℝ)^D ≠ 0 by positivity)).mp he
  have hsum := sum_le_sum (s := univ) (fun i _ => disk_estimate _ (s.lt hz i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hc : (s.n:ℝ) ≤ (N:ℝ)^D := by exact_mod_cast s.count
  apply nonneg_of_mul_nonneg_left _ (by positivity : (0:ℝ) < (N:ℝ)^D)
  linarith

private lemma log_series (x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => -(x^k).re / (k:ℝ)) (Real.log ‖1-x‖) := by
  have h := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_log (z := -x) (by simpa))
  rw [Complex.reCLM_apply, log_re, ← sub_eq_add_neg] at h
  refine h.congr_fun ?_
  intro k
  rw [Complex.reCLM_apply, div_natCast_re, pow_succ, neg_eq_neg_one_mul x, mul_pow,
    mul_right_comm ((-1:ℂ)^k), ← mul_assoc ((-1:ℂ)^k), ← mul_pow]
  simp

theorem logarithm (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun k : ℕ => -(s.moments k * r^k) / (k:ℝ)) (Real.log ‖phi D N q r‖ / (N:ℝ)^D) := by
  have hrz : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_nonneg hr]
  rw [s.factor, norm_prod, Real.log_prod]
  · refine ((hasSum_sum (s := univ) (fun i _ => log_series _ (s.lt hrz i))).div_const _).congr_fun ?_
    intro k
    simp only [moments, mul_pow, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero, ← sum_div, sum_neg_distrib, ← sum_mul]
    ring
  · intro i _
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    have hc := s.lt hrz i
    rw [← he, norm_one] at hc
    exact lt_irrefl _ hc

end Hypercubic.Spectrum
