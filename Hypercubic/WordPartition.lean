import Hypercubic.WordDegree

/-! Recover the finite activity polynomial from the same finite site sequences
that give the thermodynamic pressure. All moments are taken on the actual
physical torus, including after the first winding order. -/

noncomputable section
namespace Hypercubic.Words
open Finset

variable {D N : ℕ} [NeZero N] {q : ℝ} {μ : ℕ → ℝ}

/-- A finite integer-weighted sum for twice the kth moment, k positive. -/
def twice (D N : ℕ) [NeZero N] (u : ℝ) (k : ℕ) : ℝ :=
  (-(u^D))^k * (paths k (mark D N)).eval u⁻¹

/-- The coefficient of activity degree k, calculated from previous orders. -/
def population (D N : ℕ) [NeZero N] (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => -((N:ℝ)^D) / (2*((k+1:ℕ):ℝ)) *
      ∑ j : Fin (k+1), population D N u j.val * twice D N u (k+1-j.val)
termination_by k => k
decreasing_by exact j.isLt

def row (D N : ℕ) [NeZero N] (q : ℝ) (k : ℕ) : ℝ :=
  ∑ σ : Config D N, if downCount σ = k then weight q σ else 0

private def shift (q : ℝ) (μ : ℕ → ℝ) (σ : Config D N) (k : ℕ) : ℝ :=
  if downCount σ < k then weight q σ * μ (k-downCount σ) else 0

private lemma shift_expansion (he : Expansion (mag D N q) μ) {z : ℂ} (hz : ‖z‖ < 1)
    (σ : Config D N) :
    HasSum (fun k : ℕ => (shift q μ σ k : ℂ)*z^k)
      (((weight q σ : ℂ) * mono z σ) * ((mag D N q z-1)/2)) := by
  apply (hasSum_nat_add_iff' (downCount σ + 1)).mp
  rw [sum_eq_zero, sub_zero]
  · refine ((he z hz).mul_left ((weight q σ : ℂ) * mono z σ)).congr_fun ?_
    intro j
    have h : downCount σ < j+(downCount σ+1) := by omega
    rw [shift, if_pos h, show j+(downCount σ+1)-downCount σ = j+1 by omega, mono_eq_pow,
      show j+(downCount σ+1)=downCount σ+(j+1) by omega, pow_add]
    push_cast
    ring
  · intro j hj
    have h := mem_range.mp hj
    simp [shift, show ¬downCount σ < j by omega]

private lemma derive_expansion (D N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ => (((k:ℝ) * row D N q k : ℝ) : ℂ) * z^k)
      (z * (Q D N q).derivative.eval z) := by
  have hs (σ : Config D N) :
      HasSum (fun k : ℕ => (((k:ℝ) *
        (if downCount σ = k then weight q σ else 0) : ℝ) : ℂ) * z^k)
      ((downCount σ : ℂ)*((weight q σ : ℂ)*mono z σ)) := by
    refine (hasSum_ite_eq (downCount σ) _).congr_fun ?_
    intro k
    by_cases hm : downCount σ = k
    · subst k
      simp [mono_eq_pow, mul_assoc]
    · simp [hm, Ne.symm hm]
  rw [eval_deriv_Q]
  simpa only [row, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    using hasSum_sum (s := univ) (fun σ _ => hs σ)

private lemma raw_identity (hq : 0 < q) (hu : q ≤ 1) (he : Expansion (mag D N q) μ)
    (k : ℕ) :
    -((N:ℝ)^D) * (∑ σ : Config D N, shift q μ σ k) = (k:ℝ) * row D N q k := by
  apply congrFun (f := fun i : ℕ => -((N:ℝ)^D) * ∑ σ : Config D N, shift q μ σ i)
    (g := fun i : ℕ => (i:ℝ) * row D N q i) _ k
  apply Coefficient.series_unique (f := fun z => z * (Q D N q).derivative.eval z)
  · intro z hz
    have hne := phi_ne (D := D) N hq.le hu hz
    have hs := hasSum_sum (s := univ) (fun σ _ => shift_expansion he hz σ)
    rw [← Finset.sum_mul] at hs
    change HasSum _ (phi D N q z * ((mag D N q z-1)/2)) at hs
    have hi := hs.mul_left (-((N:ℂ)^D))
    have e : -((N:ℂ)^D) * (phi D N q z * ((mag D N q z-1)/2)) =
        z * (Q D N q).derivative.eval z := by
      have hN : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [mag_deriv N q z hne, eval_Q]
      field_simp
    rw [e] at hi
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_sum, Finset.sum_mul, mul_assoc] using hi
  · intro z _
    exact derive_expansion D N q z

lemma row_recurrence (hq : 0 < q) (hu : q ≤ 1) (he : Expansion (mag D N q) μ)
    (k : ℕ) :
    -((N:ℝ)^D) * (∑ j ∈ range k, row D N q j * μ (k-j)) =
      (k:ℝ) * row D N q k := by
  rw [← raw_identity hq hu he]
  congr 1
  unfold row
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp [shift, ite_mul]

lemma row_zero (D N : ℕ) [NeZero N] (q : ℝ) : row D N q 0 = 1 := by
  rw [row, Fintype.sum_eq_single (fun _ => false)]
  · simp [weight, bond, downCount]
  · intro σ hσ
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hσ
    have hp : 0 < downCount σ :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨mem_univ _, by simpa using hv⟩⟩
    rw [if_neg hp.ne']

lemma row_eq_population (hN : 3 ≤ N) (hq : 0 < q) (hu : q ≤ 1) (k : ℕ) :
    row D N q k = population D N (q^2) k := by
  obtain ⟨μ, he, _⟩ := has_moments (D := D) N hq hu
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [row_zero, population]
    | succ k =>
      rw [population, Fin.sum_univ_eq_sum_range
        (fun j => population D N (q^2) j * twice D N (q^2) (k+1-j))]
      have eq : (∑ j ∈ range (k+1), population D N (q^2) j * twice D N (q^2) (k+1-j)) =
          2 * ∑ j ∈ range (k+1), row D N q j * μ (k+1-j) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        rw [← ih j hj', twice, ← moment_paths hN hq hu he _ (by omega)]
        ring
      rw [eq]
      have hp : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
      have hr := row_recurrence hq hu he (k+1)
      field_simp
      linarith

lemma partition_by_population (hN : 3 ≤ N) (hq : 0 < q) (hu : q ≤ 1) (z : ℝ) :
    partition D N q z = ∑ k ∈ range (N^D+1), population D N (q^2) k * z^k := by
  simp_rw [← row_eq_population hN hq hu]
  unfold row partition
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hb : downCount σ ≤ N^D := by
    unfold downCount
    exact (card_filter_le _ _).trans (by rw [card_univ, card_site])
  rw [sum_eq_single_of_mem (downCount σ) (mem_range.mpr (by omega))]
  · rw [if_pos rfl]
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_mul]

end Hypercubic.Words

namespace Hypercubic
open Finset

variable {D : ℕ}

/-- A finite arithmetic formula for the partition sum in any real field. -/
theorem elementary_partition (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (K H : ℝ) (hK : 0 ≤ K) :
    fieldSpinSum D N K H = Real.exp ((D*K+H)*(N:ℝ)^D) *
      ∑ k ∈ range (N^D+1), Words.population D N (Real.exp (-4*K)) k *
        (Real.exp (-2*H))^k := by
  have hsq : Real.exp (-4*K) = (Real.exp (-2*K))^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [fieldSpinSum_eq, Words.partition_by_population hN (Real.exp_pos _) (q_le hK), hsq]

theorem elementary_partition_zero (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (K : ℝ) (hK : 0 ≤ K) :
    spinSum D N K = Real.exp (D*K*(N:ℝ)^D) *
      ∑ k ∈ range (N^D+1), Words.population D N (Real.exp (-4*K)) k := by
  simpa only [fieldSpinSum_zero, add_zero, mul_zero, Real.exp_zero, one_pow, mul_one]
    using elementary_partition (D := D) N hN K 0 hK

/-- Quantitative control directly on the finite expressions, universally in
dimension and uniform real field. -/
theorem elementary_series (H : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    let f := fun j : ℕ => w (j+2) *
      (1 - wordCoefficient D (Real.exp (-4*K)) (Real.exp (-2*|H|)) (j+2))
    Summable (fun j : ℕ => |f j|) ∧
      (∀ M : ℕ, 1 ≤ M → |(∑' j, f j) - ∑ j ∈ range (M-1), f j| ≤
        3/(2*((M:ℝ)+1))) := by
  have hw (j : ℕ) := field_eq_words (D := D) H hK (show 2 ≤ j+2 by omega)
  change Summable (fun j : ℕ => |w (j+2) *
    (1-wordCoefficient D (Real.exp (-4*K)) (fieldActivity H) (j+2))|) ∧ _
  constructor
  · have hs := (fieldSummable (D := D) H hK).abs
    unfold fieldTerm at hs
    simp_rw [hw] at hs
    exact hs
  · intro M hM
    have hr := field_truncation_refined (D := D) H hK hM
    unfold fieldPressure fieldApprox fieldTerm at hr
    rw [add_sub_add_left_eq_sub] at hr
    simp_rw [hw] at hr
    exact hr

end Hypercubic
