import Hypercubic.Finite
import Hypercubic.PolynomialSeries

/-! The degree estimate for the actual angular coefficient in the angular formula. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Finset Polynomial

/-- At each order the same polynomial works for every physical coupling. -/
theorem coefficient_polynomial (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D*(n-1) ∧
      ∀ K : ℝ, 0 ≤ K →
        P.eval (Real.exp (-4*K)) = outer n (ratio D (n+1) (Real.exp (-2*K))) := by
  choose P hd he using Coefficient.full_polynomial (D := D) (n+1)
  refine ⟨1 + ∑ k ∈ Finset.Ico 1 n, C (h n k) * P k, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le (by simp)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    have hk' := (Finset.mem_Ico.mp hk).2
    exact (natDegree_C_mul_le ..).trans ((hd k).trans (Nat.mul_le_mul_left D (by omega)))
  · intro K hK
    have hq := Real.exp_pos (-2*K)
    have hu : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have huq : Real.exp (-4*K) = (Real.exp (-2*K))^2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    obtain ⟨μ, hμ, hb⟩ := has_moments (D := D) (n+1) hq hu
    rw [huq, (angular_eq (D := D) (n+1) hq hu hμ hb hn).1,
      eval_add, eval_one, eval_finsetSum, B, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    rw [eval_mul, eval_C, he k _ hq hu μ hμ, Coefficient.full, if_neg hk']
    ring

end Hypercubic
