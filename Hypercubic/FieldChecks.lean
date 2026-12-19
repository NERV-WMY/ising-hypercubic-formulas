import Hypercubic.General

/-! Degree and interval bounds for the real-field angular coefficient. -/

noncomputable section
namespace Hypercubic
open Finset Polynomial
variable {D : ℕ}

theorem field_polynomial_degree (H : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D*(n-1) ∧
      ∀ K : ℝ, 0 ≤ K → P.eval (Real.exp (-4*K)) = fieldCoefficient D K H n := by
  choose P hd he using Coefficient.full_polynomial (D := D) (n+1)
  refine ⟨1 + ∑ k ∈ Finset.Ico 1 n, C (h n k * fieldActivity H ^ k) * P k, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le (by simp)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    have hk' := (Finset.mem_Ico.mp hk).2
    exact (natDegree_C_mul_le ..).trans ((hd k).trans (Nat.mul_le_mul_left D (by omega)))
  · intro K hK
    have hq := Real.exp_pos (-2*K)
    have hu := q_le hK
    have huq : Real.exp (-4*K) = (Real.exp (-2*K))^2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    obtain ⟨s⟩ := has_spectrum (D := D) (n+1) hq hu
    rw [huq, fieldCoefficient_eq H hK hn s, eval_add, eval_one, eval_finsetSum, B, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    rw [eval_mul, eval_C, he k _ hq hu s.moments s.expansion, Coefficient.full, if_neg hk']
    ring

theorem refined_coefficient_bounds (H : ℝ) {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    2/((n:ℝ)*(n+1)) ≤ fieldCoefficient D K H n ∧
      fieldCoefficient D K H n ≤ 2 - 2/((n:ℝ)*(n+1)) := by
  obtain ⟨s⟩ := has_spectrum (D := D) (n+1) (Real.exp_pos (-2*K)) (q_le hK)
  rw [fieldCoefficient_eq H hK hn s]
  have hb := abs_le.mp (damped_bound_refined s (Real.exp_pos _) (fieldActivity_pos H).le
    (fieldActivity_le H) n hn)
  constructor <;> linarith

theorem refined_zero_bounds {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    2/((n:ℝ)*(n+1)) ≤ coefficient D K n ∧
      coefficient D K n ≤ 2 - 2/((n:ℝ)*(n+1)) := by
  simpa only [fieldCoefficient_zero] using refined_coefficient_bounds (D := D) 0 hK hn

end Hypercubic
