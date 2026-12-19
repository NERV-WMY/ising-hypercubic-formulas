import Hypercubic.Finite

/-! Summable domination at zero physical field, for each finite torus. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Filter Topology

theorem dominated_term (j : ℕ) {v : ℝ} (h : |1 - v| ≤ 1) :
    ‖w (j+2) * (1 - v)‖ ≤ w (j+2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w_pos j)]
  exact mul_le_of_le_one_right (w_pos j).le h

theorem w_sum : Summable (fun j => w (j+2)) := by simpa using (w_tail 0).summable

theorem endpoint {N : ℕ} [NeZero N] {q : ℝ} (s : Spectrum D N q) (hq : 0 < q) :
    HasSum (fun j : ℕ => w (j+2) * (1 - B (j+2) s.moments))
      (Real.log (partition D N q 1) / (N:ℝ)^D) := by
  let F (r : ℝ) (j : ℕ) := w (j+2) * (1 - B (j+2) (fun k => s.moments k * r^k))
  let G (j : ℕ) := w (j+2) * (1 - B (j+2) s.moments)
  have dom (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) : ‖F r j‖ ≤ w (j+2) :=
    dominated_term j (damped_bound s hq hr hr' _ (by omega))
  have ev : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), r ∈ Set.Ico (0:ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have ht : Tendsto (fun r => ∑' j, F r j) (𝓝[<] (1:ℝ)) (𝓝 (∑' j, G j)) := by
    apply tendsto_tsum_of_dominated_convergence w_sum
    · intro j
      have h : Continuous (fun r => F r j) := by unfold F B; fun_prop
      simpa [F, G] using (h.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
    · filter_upwards [ev] with r hr
      exact dom r hr.1 hr.2.le
  have hl : Tendsto (fun r : ℝ => ‖phi D N q r‖) (𝓝[<] (1:ℝ)) (𝓝 (partition D N q 1)) := by
    rw [← norm_phi_one (D := D) N q hq, ← Complex.ofReal_one]
    have h : Continuous (fun r : ℝ => ‖phi D N q r‖) := by
      simp_rw [← eval_Q]
      fun_prop
    exact h.continuousWithinAt.tendsto
  have hu := (hl.log (partition_pos (D := D) N q hq.le 1 zero_le_one).ne').div_const ((N:ℝ)^D)
  have hh : (∑' j, G j) = Real.log (partition D N q 1) / (N:ℝ)^D := by
    apply tendsto_nhds_unique ht
    refine hu.congr' ?_
    filter_upwards [ev] with r hr
    exact (cesaro (s.logarithm r hr.1 hr.2) (damped_bound s hq hr.1 hr.2.le)).tsum_eq.symm
  rw [← hh]
  exact (show Summable G from w_sum.of_norm_bounded (by simpa [F, G] using dom 1 zero_le_one le_rfl)).hasSum

end Hypercubic
