import Hypercubic.Physical
import Hypercubic.Disk

/-! Polynomial dependence of the marked quotient coefficients on the squared
disagreement weight. All directed coordinate bonds of the periodic graph
participate in the count. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
namespace Coefficient

open Finset Polynomial Filter
open scoped Topology

variable {N : ℕ} [NeZero N] {q : ℝ} {μ : ℕ → ℝ}

private def outgoing (a b : Bool) : ℕ :=
  if a = true ∧ b = false then 1 else 0

private def exits (σ : Config D N) (d : Fin D) : ℕ :=
  ∑ v, outgoing (σ v) (σ (v + step N d))

private def exponent (σ : Config D N) : ℕ := ∑ d, exits σ d

private lemma exponent_le (σ : Config D N) : exponent σ ≤ D * downCount σ := by
  calc
    _ ≤ ∑ _d : Fin D, ∑ v, (if σ v then 1 else 0 : ℕ) := by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro v _
      cases σ v <;> cases σ (v + step N d) <;> simp [outgoing]
    _ = _ := by simp [downCount]

-- The imbalance of the two directed cut counts is a translation difference.
private lemma disagreement_count (σ : Config D N) (d : Fin D) :
    (∑ v, (if σ v = σ (v + step N d) then 0 else 1 : ℕ)) = 2 * exits σ d := by
  let p (b : Bool) : ℕ := if b then 1 else 0
  have step_count (a b : Bool) :
      (if a = b then 0 else 1 : ℕ) + p a = 2 * outgoing a b + p b := by
    cases a <;> cases b <;> simp [outgoing, p]
  have hs : ∑ v, p (σ (v + step N d)) = ∑ v, p (σ v) :=
    Equiv.sum_comp (Equiv.addRight (step N d)) (fun v => p (σ v))
  apply Nat.add_right_cancel (m := ∑ v, p (σ v))
  rw [← sum_add_distrib]
  simp_rw [step_count, sum_add_distrib, hs, ← Finset.mul_sum, exits]

private lemma weight_pow (q : ℝ) (σ : Config D N) : (q^2)^exponent σ = weight q σ := by
  unfold exponent weight
  rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro d _
  rw [← pow_mul, ← disagreement_count, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro v _
  by_cases h : σ v = σ (v + step N d) <;> simp [h, bond]

private lemma count_pos (σ : Config D N) (hs : σ ≠ fun _ => false) : 0 < downCount σ := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hs
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨mem_univ _, by simpa using hv⟩⟩

/-- The full marked quotient includes the term of degree zero, independently
of the unused entry `μ 0`. -/
def full (μ : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then 1 else 2 * μ k

lemma full_series (he : Expansion (mag D N q) μ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (full μ k : ℂ) * z^k) (mag D N q z) := by
  apply (hasSum_nat_add_iff' 1).mp
  convert! (he z hz).mul_left 2 using 1
  · funext k
    simp [full, mul_assoc]
  · simp [full]
    ring

private def shifted (q : ℝ) (μ : ℕ → ℝ) (σ : Config D N) (k : ℕ) : ℝ :=
  if downCount σ ≤ k then weight q σ * full μ (k - downCount σ) else 0

private def signed (q : ℝ) (σ : Config D N) (k : ℕ) : ℝ :=
  if downCount σ = k then sign (σ 0) * weight q σ else 0

private lemma shifted_series (he : Expansion (mag D N q) μ) {z : ℂ} (hz : ‖z‖ < 1)
    (σ : Config D N) :
    HasSum (fun k : ℕ => (shifted q μ σ k : ℂ) * z^k)
      ((weight q σ : ℂ) * mono z σ * mag D N q z) := by
  apply (hasSum_nat_add_iff' (downCount σ)).mp
  rw [sum_eq_zero, sub_zero]
  · refine ((full_series he hz).mul_left ((weight q σ : ℂ) * mono z σ)).congr_fun ?_
    intro k
    simp [shifted, mono_eq_pow, pow_add]
    ring
  · intro k hk
    simp [shifted, not_le.mpr (Finset.mem_range.mp hk)]

private lemma signed_series (q : ℝ) (z : ℂ) (σ : Config D N) :
    HasSum (fun k : ℕ => (signed q σ k : ℂ) * z^k)
      ((sign (σ 0) : ℂ) * ((weight q σ : ℂ) * mono z σ)) := by
  refine (hasSum_ite_eq (downCount σ) _).congr_fun ?_
  intro k
  by_cases hk : downCount σ = k
  · subst k
    simp [signed, mono_eq_pow, mul_assoc]
  · simp [signed, hk, Ne.symm hk]

lemma series_unique {a b : ℕ → ℝ} {f : ℂ → ℂ}
    (ha : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => (a k : ℂ) * z^k) (f z))
    (hb : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => (b k : ℂ) * z^k) (f z)) : a = b := by
  have expand (c : ℕ → ℝ)
      (hc : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => (c k : ℂ) * z^k) (f z)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun k => (c k : ℂ))) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      using hc z hz'
  have hp := (expand a ha).eq_formalMultilinearSeries (expand b hb)
  funext k
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff k) hp

private lemma recurrence (hq : 0 < q) (hu : q ≤ 1) (he : Expansion (mag D N q) μ) (k : ℕ) :
    full μ k = (∑ σ : Config D N, signed q σ k) -
      ∑ σ ∈ (univ : Finset (Config D N)).erase (fun _ => false), shifted q μ σ k := by
  have coeff : (fun j => ∑ σ : Config D N, shifted q μ σ j) =
      (fun j => ∑ σ : Config D N, signed q σ j) := by
    apply series_unique (f := marked D N q)
    · intro z hz
      have hs := hasSum_sum (s := univ) (fun σ _ => shifted_series he hz σ)
      rw [← Finset.sum_mul] at hs
      change HasSum _ (phi D N q z * mag D N q z) at hs
      rw [mag, mul_div_cancel₀ _ (phi_ne (D := D) N hq.le hu hz)] at hs
      simpa only [Complex.ofReal_sum, Finset.sum_mul] using hs
    · intro z _
      simpa only [Complex.ofReal_sum, Finset.sum_mul, marked] using
        hasSum_sum (s := univ) (fun σ _ => signed_series q z (N := N) σ)
  have hk := congrFun coeff k
  rw [← Finset.add_sum_erase _ _ (mem_univ (fun _ : Site D N => false))] at hk
  apply eq_sub_iff_add_eq.mpr
  simpa [shifted, weight, bond, downCount] using hk

-- Isolating the empty configuration gives a triangular recurrence.
-- Each remaining term of population m consumes m powers of fugacity
-- and contributes at most Dm powers of the squared weight.
theorem full_polynomial (N : ℕ) [NeZero N] (k : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D * k ∧
      ∀ (q : ℝ), 0 < q → q ≤ 1 → ∀ μ : ℕ → ℝ, Expansion (mag D N q) μ →
        P.eval (q^2) = full μ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    choose! P hd he using ih
    let A : Polynomial ℝ := ∑ σ : Config D N,
      if downCount σ = k then C (sign (σ 0)) * X^exponent σ else 0
    let S := (univ : Finset (Config D N)).erase (fun _ => false)
    let remainderPoly : Polynomial ℝ := ∑ σ ∈ S,
      if downCount σ ≤ k then X^exponent σ * P (k - downCount σ) else 0
    have lt (σ) (hσ : σ ∈ S) (hm : downCount σ ≤ k) : k - downCount σ < k := by
      have := count_pos σ (Finset.mem_erase.mp hσ).1
      omega
    refine ⟨A - remainderPoly, (natDegree_sub_le A remainderPoly).trans (max_le ?_ ?_), ?_⟩
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro σ _
      split
      · rename_i hm
        apply (natDegree_C_mul_X_pow_le _ _).trans
        rw [← hm]
        exact exponent_le σ
      · simp
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro σ hσ
      split
      · rename_i hm
        apply (natDegree_mul_le ..).trans
        rw [natDegree_X_pow]
        have hp := hd _ (lt σ hσ hm)
        have hw := exponent_le σ
        exact (Nat.add_le_add hw hp).trans (le_of_eq (by rw [← Nat.mul_add, Nat.add_sub_of_le hm]))
      · simp
    · intro q hq hu μ hμ
      rw [recurrence hq hu hμ, eval_sub]
      have hA : A.eval (q^2) = ∑ σ : Config D N, signed q σ k := by
        unfold A
        rw [eval_finsetSum]
        apply Finset.sum_congr rfl
        intro σ _
        by_cases hm : downCount σ = k
        · rw [if_pos hm, signed, if_pos hm, eval_mul, eval_C, eval_pow, eval_X, weight_pow]
        · simp [hm, signed]
      rw [hA]
      congr 1
      unfold remainderPoly
      rw [eval_finsetSum]
      apply Finset.sum_congr rfl
      intro σ hσ
      by_cases hm : downCount σ ≤ k
      · rw [if_pos hm, shifted, if_pos hm, eval_mul, eval_pow, eval_X, weight_pow,
          he _ (lt σ hσ hm) q hq hu μ hμ]
      · simp [hm, shifted]

end Coefficient
end Hypercubic
