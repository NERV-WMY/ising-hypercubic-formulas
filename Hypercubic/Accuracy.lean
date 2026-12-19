import Hypercubic.FieldSeries

/-! A tighter remainder by retaining the first Fejér average exactly. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Filter Topology Finset

def refinedTail (M : ℕ) : ℝ := 3 / (2*((M:ℝ)+1))

def majorant (j : ℕ) : ℝ := 3 / (2*((j:ℝ)+2)*(j+3))

theorem refined_tail_sum (j : ℕ) :
    HasSum (fun i : ℕ => majorant (i+j)) (refinedTail (j+1)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold majorant; positivity) _).mpr
  have hs (n : ℕ) : (∑ i ∈ range n, majorant (i+j)) =
      refinedTail (j+1) - refinedTail (n+j+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold refinedTail majorant
      push_cast
      field_simp
      ring
  simp_rw [hs]
  have ht : Tendsto (fun n : ℕ => refinedTail (n+j+1)) atTop (𝓝 0) := by
    have hv : Tendsto (fun n : ℕ => ((n+j+1 : ℕ):ℝ) + 1) atTop atTop :=
      by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp ((tendsto_add_atTop_nat 1).comp
          ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat j)))
    exact tendsto_const_nhds.div_atTop (hv.const_mul_atTop (by norm_num))
  simpa using (tendsto_const_nhds (x := refinedTail (j+1))).sub ht

theorem refined_majorant {N : ℕ} [NeZero N] {q : ℝ} (s : Spectrum D N q) (hq : 0 < q)
    (H : ℝ) (j : ℕ) :
    ‖w (j+2) * (1 - B (j+2) (fun k => s.moments k * fieldActivity H ^ k))‖ ≤
      majorant j := by
  have hb := damped_bound_refined s hq (fieldActivity_pos H).le (fieldActivity_le H) (j+2)
    (by omega)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w_pos j)]
  refine (mul_le_mul_of_nonneg_left hb (w_pos j).le).trans (le_of_eq ?_)
  unfold w majorant
  push_cast
  rw [show (j:ℝ) + 2 - 1 = j + 1 by ring]
  field_simp
  ring

variable {K : ℝ}

theorem refined_term (H : ℝ) (hK : 0 ≤ K) (j : ℕ) : ‖fieldTerm D K H j‖ ≤ majorant j := by
  obtain ⟨s⟩ := has_spectrum (D := D) (j+2+1) (Real.exp_pos (-2*K)) (coupling_le_one hK)
  rw [fieldTerm, fieldCoefficient_eq H hK (by omega) s]
  exact refined_majorant s (Real.exp_pos _) H j

private theorem refinedRemainder {f : ℕ → ℝ} {x : ℝ} (hs : HasSum f x)
    (hb : ∀ j, ‖f j‖ ≤ majorant j) (m : ℕ) :
    |x - ∑ j ∈ range m, f j| ≤ refinedTail (m+1) := by
  have hh : Summable (fun i => f (i+m)) := (summable_nat_add_iff m).mpr hs.summable
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m, add_sub_cancel_left,
    ← Real.norm_eq_abs, ← (refined_tail_sum m).tsum_eq]
  exact (norm_tsum_le_tsum_norm hh.norm).trans
    (hh.norm.tsum_le_tsum (fun i => hb (i+m)) (refined_tail_sum m).summable)

theorem field_truncation_refined (H : ℝ) (hK : 0 ≤ K) {M : ℕ} (hM : 1 ≤ M) :
    |fieldPressure D K H - fieldApprox D K H M| ≤ refinedTail M := by
  rw [fieldPressure, fieldApprox, add_sub_add_left_eq_sub]
  simpa only [Nat.sub_add_cancel hM] using
    refinedRemainder (fieldSummable (D := D) H hK).hasSum (refined_term (D := D) H hK) (M-1)

theorem field_log_refined (H : ℝ) (hK : 0 ≤ K) {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    |D*K + |H| + Real.log (partition D N (Real.exp (-2*K)) (fieldActivity H)) / (N:ℝ)^D -
      fieldApprox D K H N| ≤ refinedTail N := by
  obtain ⟨s⟩ := has_spectrum (D := D) N (Real.exp_pos _) (coupling_le_one hK)
  rw [fieldApprox, add_sub_add_left_eq_sub]
  have e : (∑ j ∈ range (N-1), fieldTerm D K H j) =
      ∑ j ∈ range (N-1), w (j+2) * (1 - B (j+2) (fun k => s.moments k * fieldActivity H ^ k)) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [fieldTerm, field_stabilized hN H hK s (by omega) (by omega)]
  rw [e]
  have hb := refined_majorant s (Real.exp_pos _) H
  simpa only [Nat.sub_add_cancel (show 1 ≤ N by omega)] using
    refinedRemainder (field_log_series s (Real.exp_pos _) (fieldActivity_pos H).le
      (fieldActivity_le H)) hb (N-1)

end Hypercubic
