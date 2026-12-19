import Hypercubic.Base

/-! The series weights, their exact tail, and the passage from the
logarithmic series to the weighted averages. -/

noncomputable section
namespace Hypercubic

open Filter
open scoped Topology

def w (n : ℕ) : ℝ := 3 / (2 * ((n : ℝ) - 1) * (n + 2))

def tail (m : ℕ) : ℝ := (1 / (m : ℝ) + 1 / (m + 1 : ℝ) + 1 / (m + 2 : ℝ)) / 2

theorem w_pos (j : ℕ) : 0 < w (j+2) := by
  unfold w
  push_cast
  rw [show (j : ℝ) + 2 - 1 = j + 1 by ring]
  positivity

private lemma w_step (j : ℕ) : w (j+2) = tail (j+1) - tail (j+2) := by
  unfold w tail
  push_cast
  rw [show (j : ℝ) + 2 - 1 = j + 1 by ring]
  field_simp
  ring

private lemma fraction_zero (x : ℝ) (m : ℕ) :
    Tendsto (fun j : ℕ => x / ((j : ℝ) + m)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat m)).const_div_atTop x

theorem tendsto_tail : Tendsto tail atTop (𝓝 0) := by
  unfold tail
  simpa using
    (((fraction_zero 1 0).add (fraction_zero 1 1)).add (fraction_zero 1 2)).div_const 2

/-- The omitted mass after retaining the terms through order `j+1`. -/
theorem w_tail (j : ℕ) : HasSum (fun i : ℕ => w (i+j+2)) (tail (j+1)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => (w_pos (i+j)).le) _).mpr
  have hs (n : ℕ) : (∑ i ∈ Finset.range n, w (i+j+2)) =
      tail (j+1) - tail (n+j+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, w_step, show n.succ+j+1 = n+j+2 by omega]
      ring
  simp_rw [hs]
  simpa [Function.comp_def, Nat.add_assoc] using
    (tendsto_const_nhds (x := tail (j+1))).sub (tendsto_tail.comp (tendsto_add_atTop_nat (j+1)))

-- After j terms (orders 2 through j+1), the k-th logarithmic coefficient
-- is multiplied by these three factors for k < j+1 and by zero otherwise.
private def damping (j k : ℕ) : ℝ :=
  (1 - (k : ℝ) / (j + 1)) * (1 - (k : ℝ) / (j + 2)) * (1 - (k : ℝ) / (j + 3))

private def truncated (a : ℕ → ℝ) (j k : ℕ) : ℝ :=
  if k < j+1 then -a k / (k : ℝ) * damping j k else 0

private lemma damping_step (j k : ℕ) :
    damping (j+1) k - damping j k = 2 * w (j+2) * h (j+2) k * k := by
  unfold damping w h
  push_cast
  rw [show (j : ℝ) + 2 - 1 = j + 1 by ring]
  field_simp
  ring

private lemma truncated_eq (a : ℕ → ℝ) {j k : ℕ} (hk : k ≤ j+1) :
    truncated a j k = -a k / (k : ℝ) * damping j k := by
  rcases hk.eq_or_lt with rfl | hl
  · have hp : (j : ℝ) + 1 ≠ 0 := by positivity
    simp [truncated, damping, div_self hp]
  · exact if_pos hl

private lemma truncated_sum (a : ℕ → ℝ) {j m : ℕ} (hj : j ≤ m) :
    (∑' k, truncated a j k) = ∑ k ∈ Finset.Ico 1 (m+1), truncated a j k := by
  apply tsum_eq_sum
  intro k hk
  by_cases he : k = 0
  · simp [truncated, he]
  · rw [Finset.mem_Ico] at hk
    exact if_neg (by omega)

private lemma weighted_finite (a : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, w (i+2) * (1 - B (i+2) a)) = ∑' k, truncated a m k := by
  induction m with
  | zero =>
    rw [truncated_sum a (le_refl 0)]
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, truncated_sum a (Nat.le_succ m),
      truncated_sum a (le_refl m.succ)]
    have hb : 1 - B (m+2) a = -2 * ∑ k ∈ Finset.Ico 1 (m+2), h (m+2) k * a k := by
      unfold B
      ring
    rw [hb, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hp : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    symm
    rw [truncated_eq a (show k ≤ m.succ+1 by omega), truncated_eq a (show k ≤ m+1 by omega),
      ← sub_eq_iff_eq_add', ← mul_sub, damping_step]
    field_simp

private lemma truncated_limit (a : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun j => truncated a j k) atTop (𝓝 (-a k / (k : ℝ))) := by
  have ht (m : ℕ) :
      Tendsto (fun j : ℕ => 1 - (k : ℝ) / ((j : ℝ) + m)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (fraction_zero k m)
  have hd : Tendsto (fun j => damping j k) atTop (𝓝 1) := by
    simpa [damping] using ((ht 1).mul (ht 2)).mul (ht 3)
  have hc := hd.const_mul (-a k / (k : ℝ))
  rw [mul_one] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop k] with j hj
  exact (truncated_eq a (by omega)).symm

private lemma truncated_bound (a : ℕ → ℝ) (j k : ℕ) :
    ‖truncated a j k‖ ≤ ‖-a k / (k : ℝ)‖ := by
  unfold truncated
  split
  · rename_i hk
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
    have factor (c : ℝ) (hc : 0 < c) : ‖1 - (k : ℝ) / (j + c)‖ ≤ 1 := by
      have hu : (k : ℝ) / (j+c) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)]
      exact sub_le_self _ (by positivity)
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    unfold damping
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (factor 1 (by norm_num)) (norm_nonneg _)
      (factor 2 (by norm_num))) (norm_nonneg _) (factor 3 (by norm_num))
  · rw [norm_zero]
    exact norm_nonneg _

/-- Conversion at an interior radius. The `k = 0` summand on the left
vanishes by the field convention for division by zero. -/
theorem cesaro {a : ℕ → ℝ} {x : ℝ} (ha : HasSum (fun k : ℕ => -a k / (k : ℝ)) x)
    (hb : ∀ n, 2 ≤ n → |1 - B n a| ≤ 1) :
    HasSum (fun j : ℕ => w (j+2) * (1 - B (j+2) a)) x := by
  have hw : Summable (fun j => w (j+2)) := by simpa using (w_tail 0).summable
  have hs : Summable (fun j => w (j+2) * (1 - B (j+2) a)) := by
    apply hw.of_norm_bounded
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w_pos j)]
    exact mul_le_of_le_one_right (w_pos j).le (hb _ (by omega))
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs.norm).mpr
  simp_rw [weighted_finite]
  rw [← ha.tsum_eq]
  exact tendsto_tsum_of_dominated_convergence ha.summable.norm (truncated_limit a)
    (Eventually.of_forall (truncated_bound a))

end Hypercubic
