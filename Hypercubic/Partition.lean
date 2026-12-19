import Hypercubic.Grid

/-!
A real uniform field contributes one Boltzmann factor at every site. The
interaction still uses each positive coordinate bond, including the seams.
The integral and the finite grid below use the same paired factors per site.
-/

noncomputable section
variable {D : ℕ}
namespace Hypercubic

/-- Physical partition sum on the periodic hypercube in a uniform reduced field. -/
def fieldSpinSum (D N : ℕ) [NeZero N] (K h : ℝ) : ℝ :=
  ∑ σ : Config D N, Real.exp
    (K * (∑ v : Site D N, ∑ d : Fin D, sign (σ v) * sign (σ (v + step N d))) +
      h * ∑ v : Site D N, sign (σ v))

/-- Relative to all spins up, each disagreeing bond costs `2*K` and each down
spin costs `2*h`. This factorization works for either sign of both parameters. -/
theorem fieldSpinSum_eq (N : ℕ) [NeZero N] (K h : ℝ) :
    fieldSpinSum D N K h = Real.exp ((D*K+h)*(N : ℝ)^D) *
      partition D N (Real.exp (-2*K)) (Real.exp (-2*h)) := by
  have hb (a b : Bool) :
      Real.exp (K * (sign a * sign b)) = Real.exp K * bond (Real.exp (-2*K)) a b := by
    cases a <;> cases b <;> simp [sign, bond, ← Real.exp_add] <;> ring_nf
  have hs (a : Bool) :
      Real.exp (h * sign a) = Real.exp h * (if a then Real.exp (-2*h) else 1) := by
    cases a <;> simp [sign, ← Real.exp_add]
    ring_nf
  rw [fieldSpinSum, partition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Real.exp_add, add_mul, Real.exp_add]
  simp only [Finset.mul_sum, Real.exp_sum, hb, hs, Finset.prod_mul_distrib,
    ← Finset.prod_filter, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_site, weight, downCount]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- Simultaneously reversing all spins negates the field term and preserves
each bond term. -/
theorem fieldSpinSum_even (N : ℕ) [NeZero N] (K h : ℝ) :
    fieldSpinSum D N K (-h) = fieldSpinSum D N K h := by
  let flip : Equiv.Perm (Config D N) := (Equiv.refl (Site D N)).arrowCongr Equiv.boolNot
  unfold fieldSpinSum
  apply Fintype.sum_equiv flip
  intro σ
  have hf (v : Site D N) : sign (flip σ v) = -sign (σ v) := by
    change sign (!(σ v)) = -sign (σ v)
    cases σ v <;> norm_num [sign]
  simp only [hf, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]

/-- One factor per site, with all positive and negative phases
in the channel. The modular predecessor is evaluated before its index. -/
def fieldProduct (D N : ℕ) [NeZero N] (K h θ : ℝ) : ℂ :=
  ∏ v : Site D N, ((Real.exp h : ℂ) + (Real.exp (-h) : ℂ) *
    channel (Real.exp (-2*K)) v θ)

theorem fieldProduct_eq (N : ℕ) [NeZero N] (K h θ : ℝ) :
    fieldProduct D N K h θ =
      (Real.exp (h*(N : ℝ)^D) : ℂ) *
        ∏ v : Site D N, (1 + (Real.exp (-2*h) : ℂ) * channel (Real.exp (-2*K)) v θ) := by
  have hv : (Real.exp (h*(N : ℝ)^D) : ℂ) = ∏ _v : Site D N, (Real.exp h : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, card_site, ← Complex.ofReal_pow,
      ← Real.exp_nat_mul, Nat.cast_pow, mul_comm]
  have hs (x : ℂ) : (Real.exp h : ℂ) * (1 + (Real.exp (-2*h) : ℂ) * x) =
      (Real.exp h : ℂ) + (Real.exp (-h) : ℂ) * x := by
    rw [mul_add, mul_one, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show h + -2*h = -h by ring]
  rw [fieldProduct, hv, ← Finset.prod_mul_distrib]
  simp_rw [hs]

theorem fieldProduct_integrable (N : ℕ) [NeZero N] (K h : ℝ) :
    IntervalIntegrable (fieldProduct D N K h) MeasureTheory.volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  unfold fieldProduct channel wave
  fun_prop

private lemma fieldSpinSum_of_mean (N : ℕ) [NeZero N] (K h : ℝ) {C S : ℂ} (hC : C ≠ 0)
    (hS : S = (Real.exp (h*(N : ℝ)^D) : ℂ) *
      (C * phi D N (Real.exp (-2*K)) (Real.exp (-2*h) : ℂ))) :
    (fieldSpinSum D N K h : ℂ) = (Real.exp (D*K*(N : ℝ)^D) : ℂ) / C * S := by
  rw [hS, phi_real, fieldSpinSum_eq, add_mul, Real.exp_add, Complex.ofReal_mul,
    Complex.ofReal_mul, mul_left_comm _ C, ← mul_assoc _ C, div_mul_cancel₀ _ hC, mul_assoc]

/-- One angular integral for the physical partition sum in any real field. -/
theorem fieldSpinSum_integral (N : ℕ) [NeZero N] (_hN : 3 ≤ N) (K h : ℝ) (hK : 0 ≤ K) :
    (fieldSpinSum D N K h : ℂ) =
      (Real.exp (D*K*(N : ℝ)^D) : ℂ) / (2 * Real.pi : ℂ) *
        (∫ θ in (0 : ℝ)..2*Real.pi, fieldProduct D N K h θ) := by
  have hq : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hI := inner_eq (D := D) N (Real.exp_pos (-2*K)) hq (Real.exp (-2*h) : ℂ) false
  simp only [innerAngle, Bool.false_eq_true, false_and, if_false, one_mul] at hI
  apply fieldSpinSum_of_mean
  · exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  · simp_rw [fieldProduct_eq (D := D) N]
    rw [intervalIntegral.integral_const_mul, hI]

/-- The same physical sum by exactly `2^(D*N^D)` equally spaced angles. -/
theorem fieldSpinSum_eq_grid (N : ℕ) [NeZero N] (_hN : 3 ≤ N) (K h : ℝ) (hK : 0 ≤ K) :
    (fieldSpinSum D N K h : ℂ) =
      (Real.exp (D*K*(N : ℝ)^D) : ℂ) / (2 : ℂ)^(D*N^D) *
        ∑ m ∈ Finset.range (2^(D*N^D)),
          fieldProduct D N K h (2 * Real.pi * m / (2 : ℝ)^(D*N^D)) := by
  have hq : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  apply fieldSpinSum_of_mean
  · norm_num
  · simp_rw [fieldProduct_eq (D := D) N]
    rw [← Finset.mul_sum, grid_sum_fugacity (D := D) N (Real.exp_pos (-2*K)) hq]


theorem fieldSpinSum_abs (N : ℕ) [NeZero N] (K H : ℝ) :
    fieldSpinSum D N K |H| = fieldSpinSum D N K H := by
  rcases le_total 0 H with hh | hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_nonpos hh, fieldSpinSum_even]

theorem fieldSpinSum_pos (N : ℕ) [NeZero N] (K H : ℝ) :
    0 < fieldSpinSum D N K H := by
  rw [fieldSpinSum_eq]
  exact mul_pos (Real.exp_pos _) (partition_pos (D := D) N _ (Real.exp_pos _).le _ (Real.exp_pos _).le)

theorem fieldSpinSum_zero (N : ℕ) [NeZero N] (K : ℝ) :
    fieldSpinSum D N K 0 = spinSum D N K := by
  simp [fieldSpinSum_eq, spinSum_eq]

theorem fieldProduct_zero (N : ℕ) [NeZero N] (K θ : ℝ) :
    fieldProduct D N K 0 θ = ∏ v : Site D N, (1 + channel (Real.exp (-2*K)) v θ) := by
  simp [fieldProduct]

/-- Finite zero-field integral with the physical normalization. -/
theorem spinSum_integral (N : ℕ) [NeZero N] (hN : 3 ≤ N) (K : ℝ) (hK : 0 ≤ K) :
    (spinSum D N K : ℂ) =
      (Real.exp (D*K*(N : ℝ)^D) : ℂ) / (2 * Real.pi : ℂ) *
        (∫ θ in (0 : ℝ)..2*Real.pi, ∏ v : Site D N, (1 + channel (Real.exp (-2*K)) v θ)) := by
  simpa only [fieldSpinSum_zero, fieldProduct_zero] using fieldSpinSum_integral (D := D) N hN K 0 hK

/-- Exact sampling with one grid bit per bond, including the wrapping bonds. -/
theorem spinSum_eq_grid (N : ℕ) [NeZero N] (hN : 3 ≤ N) (K : ℝ) (hK : 0 ≤ K) :
    (spinSum D N K : ℂ) =
      (Real.exp (D*K*(N : ℝ)^D) : ℂ) / (2 : ℂ)^(D*N^D) *
        ∑ m ∈ Finset.range (2^(D*N^D)), ∏ v : Site D N,
          (1 + channel (Real.exp (-2*K)) v (2 * Real.pi * m / (2 : ℝ)^(D*N^D))) := by
  simpa only [fieldSpinSum_zero, fieldProduct_zero] using fieldSpinSum_eq_grid (D := D) N hN K 0 hK

theorem integral_exists (N : ℕ) [NeZero N] (K : ℝ) :
    IntervalIntegrable (fun θ => ∏ v : Site D N, (1 + channel (Real.exp (-2*K)) v θ))
      MeasureTheory.volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  unfold channel wave
  fun_prop

end Hypercubic
