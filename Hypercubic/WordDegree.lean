import Hypercubic.WordPositive
import Hypercubic.WordSeries
import Hypercubic.FieldChecks

/-! Explicit finite arithmetic at every index and the precise polynomial degree.
Reflection turns a question about the highest power into evaluation at zero. -/

noncomputable section
namespace Hypercubic
open Finset Polynomial Filter Topology
variable {D : ℕ}

/-- No integrals enter this expression. The torus side is n+1 throughout. -/
def wordCoefficient (D : ℕ) (u ρ : ℝ) (n : ℕ) : ℝ :=
  1 + ∑ k ∈ Ico 1 n, h n k * ρ^k * (-(u^D))^k *
    (Words.paths k (Words.mark D (n+1))).eval u⁻¹

theorem field_eq_words (H : ℝ) {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    fieldCoefficient D K H n = wordCoefficient D (Real.exp (-4*K)) (fieldActivity H) n := by
  have hq := Real.exp_pos (-2*K)
  have hu := q_le hK
  have hsq : Real.exp (-4*K) = (Real.exp (-2*K))^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨s⟩ := has_spectrum (D := D) (n+1) hq hu
  rw [fieldCoefficient_eq H hK hn s, wordCoefficient, hsq, B, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hsum := Words.moment_paths (by omega : 3 ≤ n+1) hq hu s.expansion k (mem_Ico.mp hk).1
  linear_combination h n k * fieldActivity H ^ k * hsum

theorem coefficient_eq_words {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    coefficient D K n = wordCoefficient D (Real.exp (-4*K)) 1 n := by
  simpa only [fieldCoefficient_zero, fieldActivity, abs_zero, mul_zero, Real.exp_zero]
    using field_eq_words (D := D) 0 hK hn

theorem elementary_field_limit (H : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fieldPeriodicPressure D K H) atTop
      (𝓝 (D*K + |H| + ∑' j : ℕ, w (j+2) *
        (1 - wordCoefficient D (Real.exp (-4*K)) (Real.exp (-2*|H|)) (j+2)))) := by
  have hw (j : ℕ) := field_eq_words (D := D) H hK (show 2 ≤ j+2 by omega)
  have lim := field_pressure_limit (D := D) H hK
  unfold fieldPressure fieldTerm at lim
  simp_rw [hw] at lim
  exact lim

theorem elementary_limit {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (periodicPressure D K) atTop
      (𝓝 (D*K + ∑' j : ℕ, w (j+2) *
        (1 - wordCoefficient D (Real.exp (-4*K)) 1 (j+2)))) := by
  have hw (j : ℕ) := coefficient_eq_words (D := D) hK (show 2 ≤ j+2 by omega)
  have lim := pressure_limit (D := D) hK
  unfold pressure term at lim
  simp_rw [hw] at lim
  exact lim

namespace Words

def reflected (D n : ℕ) (ρ : ℝ) : Polynomial ℝ :=
  X^(D*(n-1)) + ∑ k ∈ Ico 1 n, C (h n k * ρ^k * (-1)^k) * X^(D*(n-1-k)) *
    paths k (mark D (n+1))

lemma reflected_eval (D n : ℕ) (ρ t : ℝ) (ht : 0 < t) :
    (reflected D n ρ).eval t = wordCoefficient D t⁻¹ ρ n * t^(D*(n-1)) := by
  rw [reflected, eval_add, eval_X_pow, eval_finsetSum, wordCoefficient, add_mul,
    one_mul, Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hn := (mem_Ico.mp hk).2
  have hpow : (t⁻¹ ^ D)^k * t^(D*(n-1)) = t^(D*(n-1-k)) := by
    have hp : D*(n-1) = D*k + D*(n-1-k) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (show k ≤ n-1 by omega)]
    rw [← pow_mul, inv_pow, hp, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]
  rw [eval_mul, eval_mul, eval_C, eval_X_pow, inv_inv, ← hpow, ← neg_one_mul (t⁻¹ ^ D), mul_pow]
  ring

lemma reflected_zero [NeZero D] {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hr : 0 < ρ) :
    (reflected D n ρ).eval 0 ≠ 0 := by
  rw [reflected, eval_add, eval_X_pow, zero_pow
    (Nat.mul_ne_zero (NeZero.ne D) (by omega : n-1 ≠ 0)), zero_add, eval_finsetSum]
  have hlast : n-1 ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, by omega⟩
  rw [sum_eq_single_of_mem (n-1) hlast]
  · rw [eval_mul, eval_mul, eval_C, eval_X_pow, Nat.sub_self, Nat.mul_zero, pow_zero, mul_one]
    have hp : 0 < h n (n-1) := by
      have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [h, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp.ne' (pow_ne_zero _ hr.ne'))
      (pow_ne_zero _ (by norm_num))) (paths_mark_pos _).ne'
  · intro k hk he
    have hlt := (mem_Ico.mp hk).2
    simp only [eval_mul, eval_X_pow,
      zero_pow (Nat.mul_ne_zero (NeZero.ne D) (by omega : n-1-k ≠ 0)), mul_zero, zero_mul]

lemma reflect_eq {n : ℕ} {ρ : ℝ} {P : Polynomial ℝ} (hd : P.natDegree ≤ D*(n-1))
    (he : ∀ K : ℝ, 0 ≤ K → P.eval (Real.exp (-4*K)) =
      wordCoefficient D (Real.exp (-4*K)) ρ n) :
    P.reflect (D*(n-1)) = reflected D n ρ := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (1:ℝ)).mono
  intro t ht
  have ht1 : 1 ≤ t := ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  let : Invertible t := invertibleOfNonzero ht0.ne'
  have hd' : (P.reflect (D*(n-1))).natDegree ≤ D*(n-1) :=
    natDegree_reflect_le.trans (max_le le_rfl hd)
  have hR := eval₂_reflect_mul_pow (RingHom.id ℝ) t _ _ hd'
  rw [eval₂_id, eval₂_id, reflect_reflect, invOf_eq_inv] at hR
  have hf := he (Real.log t / 4) (div_nonneg (Real.log_nonneg ht1) (by norm_num))
  rw [show -4 * (Real.log t / 4) = -Real.log t by ring, Real.exp_neg,
    Real.exp_log ht0] at hf
  change (P.reflect (D*(n-1))).eval t = _
  rw [← hR, hf, reflected_eval D n ρ t ht0]

end Words

theorem field_exact_degree [NeZero D] (H : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Polynomial ℝ, P.natDegree = D*(n-1) ∧
      ∀ K : ℝ, 0 ≤ K → P.eval (Real.exp (-4*K)) = fieldCoefficient D K H n := by
  obtain ⟨P, hd, he⟩ := field_polynomial_degree (D := D) H n hn
  refine ⟨P, le_antisymm hd ?_, he⟩
  have hr := Words.reflect_eq (D := D) (n := n) (ρ := fieldActivity H) hd
    (fun K hK => (he K hK).trans (field_eq_words H hK hn))
  have hne := Words.reflected_zero (D := D) hn (fieldActivity_pos H)
  rw [← hr, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at hne
  exact le_natDegree_of_ne_zero hne

theorem exact_degree [NeZero D] (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Polynomial ℝ, P.natDegree = D*(n-1) ∧
      ∀ K : ℝ, 0 ≤ K → P.eval (Real.exp (-4*K)) = coefficient D K n := by
  simpa only [fieldCoefficient_zero] using field_exact_degree (D := D) 0 n hn

end Hypercubic
