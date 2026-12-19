import Hypercubic.Endpoint
import Hypercubic.Local

/-! The two-angle series for the zero-field hypercubic pressure. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Filter Topology Finset

/-- Only the coupling and the index are inputs. -/
def coefficient (D : ℕ) (K : ℝ) (n : ℕ) : ℝ :=
  outer n (ratio D (n+1) (Real.exp (-2*K)))

/-- Index zero corresponds to n = 2. -/
def term (D : ℕ) (K : ℝ) (j : ℕ) : ℝ :=
  w (j+2) * (1 - coefficient D K (j+2))

def pressure (D : ℕ) (K : ℝ) : ℝ := D*K + ∑' j, term D K j

/-- Sum through index M inclusive, empty correction when M = 1. -/
def approxPressure (D : ℕ) (K : ℝ) (M : ℕ) : ℝ := D*K + ∑ j ∈ range (M-1), term D K j

variable {K : ℝ}

lemma q_le (hK : 0 ≤ K) : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

theorem coefficient_bound (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    coefficient D K n ∈ Set.Icc (0:ℝ) 2 := by
  obtain ⟨μ, he, hb⟩ := has_moments (D := D) (n+1) (Real.exp_pos _) (q_le hK)
  obtain ⟨eq, bd⟩ := angular_eq (D := D) (n+1) (Real.exp_pos _) (q_le hK) he hb hn
  rw [coefficient, eq, Set.mem_Icc]
  rw [abs_le] at bd
  constructor <;> linarith

theorem term_bound (hK : 0 ≤ K) (j : ℕ) : ‖term D K j‖ ≤ w (j+2) := by
  have h := coefficient_bound (D := D) hK (n := j+2) (by omega)
  rw [Set.mem_Icc] at h
  apply dominated_term
  rw [abs_le]
  constructor <;> linarith

theorem series_summable (hK : 0 ≤ K) : Summable (term D K) :=
  w_sum.of_norm_bounded (term_bound (D := D) hK)

private theorem remainder {f : ℕ → ℝ} {x : ℝ} (hs : HasSum f x)
    (hb : ∀ j, ‖f j‖ ≤ w (j+2)) (m : ℕ) :
    |x - ∑ j ∈ range m, f j| ≤ tail (m+1) := by
  have hh : Summable (fun i => f (i+m)) := (summable_nat_add_iff m).mpr hs.summable
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m, add_sub_cancel_left,
    ← Real.norm_eq_abs, ← (w_tail m).tsum_eq]
  exact (norm_tsum_le_tsum_norm hh.norm).trans
    (hh.norm.tsum_le_tsum (fun i => hb (i+m)) (w_tail m).summable)

/-- The deterministic error does not depend on the coupling. -/
theorem truncation (hK : 0 ≤ K) {M : ℕ} (hM : 1 ≤ M) :
    |pressure D K - approxPressure D K M| ≤ tail M := by
  rw [pressure, approxPressure, add_sub_add_left_eq_sub]
  simpa only [Nat.sub_add_cancel hM] using
    remainder (series_summable (D := D) hK).hasSum (term_bound (D := D) hK) (M-1)

/-- The range of indices for which the formula is already exact on this torus. -/
theorem stabilized {N : ℕ} [NeZero N] (hN : 3 ≤ N) (hK : 0 ≤ K)
    {μ : ℕ → ℝ} (he : Expansion (mag D N (Real.exp (-2*K))) μ)
    {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) : coefficient D K n = B n μ := by
  obtain ⟨ν, hv, hb⟩ := has_moments (D := D) (n+1) (Real.exp_pos _) (q_le hK)
  rw [coefficient, (angular_eq (D := D) (n+1) (Real.exp_pos _) (q_le hK) hv hb hn).1]
  unfold B
  congr 2
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
  rw [local_moments (by omega : 3 ≤ n+1) hN (Real.exp_pos _) (q_le hK) hv he
    (by omega : 0 < k) (by omega) (by omega)]

theorem torus_truncation (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |periodicPressure D K N - approxPressure D K N| ≤ tail N := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨s⟩ := has_spectrum (D := D) N (Real.exp_pos _) (q_le hK)
  rw [periodic_eq, approxPressure, add_sub_add_left_eq_sub]
  have e : (∑ j ∈ range (N-1), term D K j) =
      ∑ j ∈ range (N-1), w (j+2) * (1 - B (j+2) s.moments) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [term, stabilized hN hK s.expansion (by omega) (by omega)]
  rw [e]
  have hb (j : ℕ) := dominated_term j
    (angular_eq (D := D) N (Real.exp_pos _) (q_le hK) s.expansion s.moments_le
      (show 2 ≤ j+2 by omega)).2
  simpa only [Nat.sub_add_cancel (show 1 ≤ N by omega)] using
    remainder (endpoint s (Real.exp_pos _)) hb (N-1)

/-- Finite-size error with both the finite volume and the series evaluated at K. -/
theorem torus_error (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |periodicPressure D K N - pressure D K| ≤ 2 * tail N := by
  rw [two_mul]
  refine (abs_sub_le _ (approxPressure D K N) _).trans (add_le_add (torus_truncation (D := D) hK hN) ?_)
  rw [abs_sub_comm]
  exact truncation (D := D) hK (by omega)

theorem uniform_series : TendstoUniformlyOn (fun M K => approxPressure D K M)
    (pressure D) atTop (Set.Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, tendsto_tail.eventually (gt_mem_nhds hε)] with M hM ht
  intro K hK
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (truncation (D := D) hK hM) ht

/-- Limit starting at the actual periodic spin sum. -/
theorem pressure_limit (hK : 0 ≤ K) :
    Tendsto (periodicPressure D K) atTop (𝓝 (pressure D K)) := by
  have ht : Tendsto (fun N => 2 * tail N) atTop (𝓝 0) := by
    simpa using tendsto_tail.const_mul (2:ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 3, ht.eventually (gt_mem_nhds hε)] with N hN hε'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (torus_error (D := D) hK hN) hε'

end Hypercubic
