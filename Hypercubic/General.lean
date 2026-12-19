import Hypercubic.Accuracy
import Hypercubic.Partition
import Hypercubic.Limits
import Hypercubic.FieldDisplay
import Hypercubic.Pressure
import Hypercubic.Kernel
import Hypercubic.Polynomial

/-! Public statements of the hypercubic pressure formula. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Filter Topology

/-- The zero-field pressure. The thermodynamic limit and both error statements
use the same explicitly defined sequence of angular integrals. -/
theorem pressure_formula (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (periodicPressure D K) atTop (𝓝 (pressure D K)) ∧
    Summable (fun j => |term D K j|) ∧
    (∀ M : ℕ, 1 ≤ M → |pressure D K - approxPressure D K M| ≤ tail M) ∧
    (∀ N : ℕ, 3 ≤ N → |periodicPressure D K N - pressure D K| ≤ 2 * tail N) :=
  ⟨pressure_limit (D := D) hK, (series_summable (D := D) hK).abs, fun _ => truncation (D := D) hK,
    fun _ => torus_error (D := D) hK⟩

/-- The same limit with the sum, weight, angular ratio and side length visible.
The index j starts at zero, so the paper's n = j + 2 and L = j + 3. -/
theorem two_angle_limit (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (periodicPressure D K) atTop
      (𝓝 (D*K + ∑' j : ℕ, 3 / (2 * (((j+2:ℕ):ℝ) - 1) * (((j+2:ℕ):ℝ) + 2)) *
        (1 - outer (j+2) (ratio D (j+3) (Real.exp (-2*K)))))) :=
  pressure_limit (D := D) hK

theorem polynomial_degree (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D*(n-1) ∧
      ∀ K : ℝ, 0 ≤ K → P.eval (Real.exp (-4*K)) = coefficient D K n :=
  coefficient_polynomial (D := D) n hn

/-- Well-defined division and pointwise nonnegativity for the outer integral. -/
theorem angular_sign (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    let z := (radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ))
    let q := Real.exp (-2*K)
    innerAngle D (n+1) q z false ≠ 0 ∧
      0 ≤ kernel n t * (ratio D (n+1) q z).re := by
  intro z q
  have hq : 0 < q := Real.exp_pos _
  have hu : q ≤ 1 := q_le hK
  refine ⟨denominator (D := D) _ hq hu hn _, mul_nonneg (kernel_nonneg hn _) ?_⟩
  obtain ⟨s⟩ := has_spectrum (D := D) (n+1) hq hu
  rw [ratio_eq (D := D) _ hq hu]
  refine s.nonneg _ ?_
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ radius n := by
    unfold radius
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  change ‖(radius n:ℂ) * FilterProof.unitPt t‖ < 1
  rw [FilterProof.norm_radialPt hr t]
  unfold radius
  exact sub_lt_self _ (by positivity)

/-- Absolute convergence is uniform on the full physical half-line. -/
theorem uniform_absolute :
    TendstoUniformlyOn (fun m K => ∑ j ∈ Finset.range m, |term D K j|)
      (fun K => ∑' j, |term D K j|) atTop (Set.Ici 0) := by
  apply tendstoUniformlyOn_tsum_nat (f := fun j K => |term D K j|) w_sum
  intro j K hK
  simpa only [Real.norm_eq_abs, abs_abs] using term_bound (D := D) hK j

/-- Natural logarithm per spin. The value at side zero is immaterial to the limit. -/
def fieldPeriodicPressure (D : ℕ) (K H : ℝ) (N : ℕ) : ℝ :=
  if h : N = 0 then 0 else
    have : NeZero N := ⟨h⟩
    Real.log (fieldSpinSum D N K H) / (N:ℝ)^D

theorem fieldPeriodic_eq (N : ℕ) [NeZero N] (K H : ℝ) :
    fieldPeriodicPressure D K H N = D*K + |H| +
      Real.log (partition D N (Real.exp (-2*K)) (fieldActivity H)) / (N:ℝ)^D := by
  have hp := partition_pos (D := D) N _ (Real.exp_pos (-2*K)).le _ (fieldActivity_pos H).le
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fieldPeriodicPressure, dif_neg (NeZero.ne N)]
  change Real.log (fieldSpinSum D N K H) / (N:ℝ)^D = _
  rw [← fieldSpinSum_abs, fieldSpinSum_eq]
  unfold fieldActivity at *
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

variable {K : ℝ}

theorem field_torus_truncation (H : ℝ) (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |fieldPeriodicPressure D K H N - fieldApprox D K H N| ≤ tail N := by
  have : NeZero N := ⟨by omega⟩
  rw [fieldPeriodic_eq]
  exact field_log_truncation (D := D) H hK hN

theorem field_torus_error (H : ℝ) (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |fieldPeriodicPressure D K H N - fieldPressure D K H| ≤ 2 * tail N := by
  rw [two_mul]
  refine (abs_sub_le _ (fieldApprox D K H N) _).trans
    (add_le_add (field_torus_truncation (D := D) H hK hN) ?_)
  rw [abs_sub_comm]
  exact field_truncation (D := D) H hK (by omega)

theorem field_pressure_limit (H : ℝ) (hK : 0 ≤ K) :
    Tendsto (fieldPeriodicPressure D K H) atTop (𝓝 (fieldPressure D K H)) := by
  have ht : Tendsto (fun N => 2 * tail N) atTop (𝓝 0) := by
    simpa using tendsto_tail.const_mul (2:ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 3, ht.eventually (gt_mem_nhds hε)] with N hN hε'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (field_torus_error (D := D) H hK hN) hε'

/-- The pressure with the printed two-angle coefficient. Put n = j + 2. -/
theorem field_display_limit (H : ℝ) (hK : 0 ≤ K) :
    Tendsto (fieldPeriodicPressure D K H) atTop
      (𝓝 (D*K + |H| + ∑' j : ℕ,
        3 / (2 * (((j+2:ℕ):ℝ) - 1) * (((j+2:ℕ):ℝ) + 2)) *
        (1 - displayedCoefficient D K H (j+2)))) := by
  simp_rw [← fieldCoefficient_display]
  exact field_pressure_limit (D := D) H hK

theorem field_pressure_formula (H : ℝ) (hK : 0 ≤ K) :
    Tendsto (fieldPeriodicPressure D K H) atTop (𝓝 (fieldPressure D K H)) ∧
    Summable (fun j => |fieldTerm D K H j|) ∧
    (∀ M, 1 ≤ M → |fieldPressure D K H - fieldApprox D K H M| ≤ tail M) ∧
    (∀ N, 3 ≤ N → |fieldPeriodicPressure D K H N - fieldPressure D K H| ≤ 2 * tail N) := by
  exact ⟨field_pressure_limit (D := D) H hK, (fieldSummable (D := D) H hK).abs,
    fun _ hM => field_truncation (D := D) H hK hM, fun _ hN => field_torus_error (D := D) H hK hN⟩


/-- At zero field the displayed weighted contour is exactly the original one. -/
theorem fieldCoefficient_zero (K : ℝ) (n : ℕ) :
    fieldCoefficient D K 0 n = coefficient D K n := by
  simp [fieldCoefficient, fieldActivity, fieldOuter, fieldKernel, coefficient, outer,
    kernel, one_div, inv_pow]

theorem fieldPressure_zero (K : ℝ) : fieldPressure D K 0 = pressure D K := by
  simp [fieldPressure, fieldTerm, fieldCoefficient_zero, pressure, term]

theorem displayed_zero_limit (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (periodicPressure D K) atTop
      (𝓝 (D*K + ∑' j : ℕ,
        3 / (2 * (((j+2:ℕ):ℝ) - 1) * (((j+2:ℕ):ℝ) + 2)) *
        (1 - displayedCoefficient D K 0 (j+2)))) := by
  simp_rw [← fieldCoefficient_display, fieldCoefficient_zero]
  exact pressure_limit (D := D) hK

theorem field_angular_sign (H : ℝ) {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    let z := (radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ))
    0 ≤ fieldKernel n (fieldActivity H) t * (ratio D (n+1) (Real.exp (-2*K)) z).re := by
  intro z
  refine mul_nonneg (FilterProof.fieldKernel_nonneg hn (fieldActivity_pos H).le
    (fieldActivity_le H) t) ?_
  obtain ⟨s⟩ := has_spectrum (D := D) (n+1) (Real.exp_pos (-2*K)) (q_le hK)
  rw [ratio_eq (D := D) _ (Real.exp_pos _) (q_le hK)]
  apply s.nonneg
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ radius n := by
    unfold radius
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  change ‖(radius n:ℂ) * FilterProof.unitPt t‖ < 1
  rw [FilterProof.norm_radialPt hr t]
  exact sub_lt_self _ (by positivity)

theorem field_pressure_bounds [NeZero D] (H : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ fieldPressure D K H - (D*K + |H|) ∧
    fieldPressure D K H - (D*K + |H|) ≤ D * Real.log (1 + Real.exp (-2*K)) := by
  have lim := (field_pressure_limit (D := D) H hK).sub_const (D*K + |H|)
  have bd : ∀ᶠ N : ℕ in atTop, 0 ≤ fieldPeriodicPressure D K H N - (D*K+|H|) ∧
      fieldPeriodicPressure D K H N - (D*K+|H|) ≤
        Real.log 2 / (N:ℝ)^D + D*Real.log (1+Real.exp (-2*K)) := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    let : NeZero N := ⟨by omega⟩
    rw [fieldPeriodic_eq, add_sub_cancel_left]
    exact log_partition_bounds (D := D) N (Real.exp_pos _).le (fieldActivity_pos H).le (fieldActivity_le H)
  refine ⟨ge_of_tendsto lim (bd.mono fun _ h => h.1), ?_⟩
  have ht := (log_two_per_spin (D := D)).add_const (D * Real.log (1 + Real.exp (-2*K)))
  rw [zero_add] at ht
  exact le_of_tendsto_of_tendsto lim ht (bd.mono fun _ h => h.2)

theorem refined_truncation {K : ℝ} (hK : 0 ≤ K) {M : ℕ} (hM : 1 ≤ M) :
    |pressure D K - approxPressure D K M| ≤ refinedTail M := by
  simpa only [fieldPressure_zero, fieldApprox, abs_zero, add_zero, fieldTerm, fieldCoefficient_zero,
    approxPressure, term] using field_truncation_refined (D := D) 0 hK hM

theorem refined_field_torus (H : ℝ) {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |fieldPeriodicPressure D K H N - fieldPressure D K H| ≤ 2 * refinedTail N := by
  let : NeZero N := ⟨by omega⟩
  rw [two_mul, fieldPeriodic_eq]
  refine (abs_sub_le _ (fieldApprox D K H N) _).trans (add_le_add (field_log_refined (D := D) H hK hN) ?_)
  rw [abs_sub_comm]
  exact field_truncation_refined (D := D) H hK (by omega)

theorem refined_torus {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |periodicPressure D K N - pressure D K| ≤ 2 * refinedTail N := by
  simpa only [fieldPressure_zero, fieldPeriodicPressure, fieldSpinSum_zero, periodicPressure]
    using refined_field_torus (D := D) 0 hK hN

end Hypercubic
