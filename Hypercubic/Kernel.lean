import Hypercubic.FieldFilter

/-!
The displayed outer kernel carries inverse powers of the radius. Positivity
follows from the second differences of its own coefficients. Here `gram m t`
is m times the Fejér polynomial, including the full normalization.
-/

noncomputable section
namespace Hypercubic
namespace FilterProof

private def dirichlet (n : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Ico 1 n, mode k t

private lemma dirichlet_step {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    dirichlet (n+1) t = dirichlet n t + 2 * mode n t := by
  rw [dirichlet, dirichlet, Finset.sum_Ico_succ_top hn]
  ring

private lemma gram_dirichlet {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    gram (n+1) t = gram n t + dirichlet (n+1) t := by
  have extend : (∑ k ∈ Finset.Ico 1 (n+1), ((n:ℝ) - k) * mode k t) =
      ∑ k ∈ Finset.Ico 1 n, ((n:ℝ) - k) * mode k t := by
    rw [Finset.sum_Ico_succ_top hn]
    simp
  have e : (∑ k ∈ Finset.Ico 1 (n+1), ((n:ℝ) + 1 - k) * mode k t) =
      (∑ k ∈ Finset.Ico 1 n, ((n:ℝ) - k) * mode k t) +
      ∑ k ∈ Finset.Ico 1 (n+1), mode k t := by
    rw [← extend, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [gram_triangle (by omega), gram_triangle hn, triangle, triangle, Nat.cast_add,
    Nat.cast_one, e, dirichlet]
  ring

/-- Twice summing by parts. The two upper boundary terms are retained. -/
private lemma second_difference_sum {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (t : ℝ) :
    (∑ j ∈ Finset.range n, (a j - 2 * a (j+1) + a (j+2)) * gram (j+1) t) =
    a 0 + 2 * (∑ k ∈ Finset.Ico 1 n, a k * mode k t) +
      (a (n+1) - a n) * gram n t - a n * dirichlet n t := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [gram, dirichlet]
    ring
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hn, gram_dirichlet hn,
      dirichlet_step hn]
    ring

private def coeff (n k : ℕ) : ℝ := h n k * (radius n ^ k)⁻¹

private lemma coeff_zero {n : ℕ} (hn : 2 ≤ n) : coeff n 0 = 1 := by
  have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
  simp only [coeff, h, Nat.cast_zero, sub_zero, pow_zero, inv_one, mul_one]
  exact div_self (by positivity)

private lemma coeff_end (n : ℕ) : coeff n n = 0 ∧ coeff n (n+1) = 0 := by
  simp [coeff, h]

private lemma kernel_expansion {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    kernel n t = ∑ j ∈ Finset.range n,
      (coeff n j - 2 * coeff n (j+1) + coeff n (j+2)) * gram (j+1) t := by
  rw [second_difference_sum (by omega), coeff_zero hn, (coeff_end n).1, (coeff_end n).2]
  simp only [sub_zero, zero_mul, add_zero]
  rfl

private lemma radius_positive {n : ℕ} (hn : 2 ≤ n) : 0 < radius n := by
  have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private lemma scaled_coeff {n : ℕ} (hn : 2 ≤ n) (k b : ℕ) :
    ((n:ℝ) * (n+1) * radius n ^ (k+b)) * coeff n k =
      ((n:ℝ) - k) * (n+1 - (k:ℝ)) * radius n ^ b := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp := radius_positive hn
  rw [coeff, h, pow_add]
  field_simp

/-- At k = m - 1 the quantity n - k is j + 1 in the paper. The argument
covers m = n because both endpoint values of the coefficient vanish. -/
private lemma coeff_convex {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    0 ≤ coeff n k - 2 * coeff n (k+1) + coeff n (k+2) := by
  let δ := 1 / (2 * (n : ℝ))
  let d := (n : ℝ) - k
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp := radius_positive hn
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hk.le)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have he : ((n:ℝ) * (n+1) * radius n ^ (k+2)) *
      (coeff n k - 2 * coeff n (k+1) + coeff n (k+2)) =
      2 - 4 * d * δ + d * (d+1) * δ^2 := by
    have e₀ := scaled_coeff hn (k+2) 0
    rw [Nat.add_zero, pow_zero, mul_one] at e₀
    rw [mul_add _ (_ - _), mul_sub, mul_left_comm _ 2,
      scaled_coeff hn k 2, scaled_coeff hn (k+1) 1, e₀]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_one]
    change _ = 2 - 4 * ((n:ℝ) - k) * δ + ((n:ℝ) - k) * ((n:ℝ) - k + 1) * δ^2
    rw [show radius n = 1 - δ from rfl]
    ring
  have hmain : 4 * d * δ ≤ 2 := by
    calc
      _ ≤ 4 * (n:ℝ) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ
        unfold d
        linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = 2 := by unfold δ; field_simp; ring
  apply nonneg_of_mul_nonneg_right _ (show 0 < (n:ℝ) * (n+1) * radius n ^ (k+2) by positivity)
  rw [he]
  exact add_nonneg (sub_nonneg.mpr hmain) (by positivity)

private lemma positive_kernel {n : ℕ} (hn : 2 ≤ n) (t : ℝ) : 0 ≤ kernel n t := by
  rw [kernel_expansion hn]
  exact Finset.sum_nonneg fun j hj =>
    mul_nonneg (coeff_convex hn (Finset.mem_range.mp hj)) (gram_nonneg _ _)

private lemma coeff_mono {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    coeff n (k+1) ≤ coeff n k := by
  induction hk using Nat.decreasingInduction with
  | self => simp only [(coeff_end n).1, (coeff_end n).2, le_refl]
  | of_succ k h ih =>
    have hd := coeff_convex hn h
    change coeff n (k+2) ≤ coeff n (k+1) at ih
    linarith

private lemma damped_convex {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ coeff n k * ρ^k - 2 * (coeff n (k+1) * ρ^(k+1)) + coeff n (k+2) * ρ^(k+2) := by
  have hv : 0 ≤ coeff n k := by
    have hrn := radius_positive hn
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk.le
    unfold coeff h
    exact mul_nonneg
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) (by positivity)
  have hm := sub_nonneg.mpr (coeff_mono hn hk.le)
  have hd := coeff_convex hn hk
  have ht := sub_nonneg.mpr hu
  exact le_trans (show 0 ≤ ρ^k * ((1-ρ)^2 * coeff n k +
      2*ρ*(1-ρ)*(coeff n k - coeff n (k+1)) +
      ρ^2*(coeff n k - 2*coeff n (k+1) + coeff n (k+2))) from
        mul_nonneg (by positivity) (add_nonneg
          (add_nonneg (mul_nonneg (sq_nonneg _) hv) (mul_nonneg (by positivity) hm))
          (mul_nonneg (sq_nonneg _) hd))) (le_of_eq (by ring))

theorem fieldKernel_nonneg {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (t : ℝ) : 0 ≤ fieldKernel n ρ t := by
  let a (k : ℕ) := coeff n k * ρ^k
  have hs : 0 ≤ ∑ j ∈ Finset.range n, (a j - 2*a (j+1) + a (j+2)) * gram (j+1) t :=
    Finset.sum_nonneg fun j hj =>
      mul_nonneg (damped_convex hn (Finset.mem_range.mp hj) hr hu) (gram_nonneg _ _)
  rw [second_difference_sum (by omega)] at hs
  have h₀ : a 0 = 1 := by simp [a, coeff_zero hn]
  have h₁ : a n = 0 := by simp [a, (coeff_end n).1]
  have h₂ : a (n+1) = 0 := by simp [a, (coeff_end n).2]
  simp only [h₀, h₁, h₂, sub_zero, zero_mul, add_zero] at hs
  have hx (k : ℕ) : a k = h n k * (ρ / radius n)^k := by
    rw [div_pow, div_eq_mul_inv]
    unfold a coeff
    ring
  simp_rw [hx] at hs
  exact hs

end FilterProof

/-- The inverse radius powers in the outer integral preserve nonnegativity
of the complete trigonometric kernel. -/
theorem kernel_nonneg {n : ℕ} (hn : 2 ≤ n) (t : ℝ) : 0 ≤ kernel n t :=
  FilterProof.positive_kernel hn t

end Hypercubic
