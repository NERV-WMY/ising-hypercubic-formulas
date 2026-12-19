import Hypercubic.FilterFejer

/-!
Weighted Fejér averaging, followed by the identification of the displayed
outer integral. The proof is independent of the construction of M.
-/

noncomputable section
namespace Hypercubic
namespace FilterProof

private def scaled (n : ℕ) (μ : ℕ → ℝ) : ℝ :=
  (n:ℝ) * (n+1) + 2 * ∑ k ∈ Finset.Ico 1 n,
    ((n:ℝ) - k) * (n+1 - (k:ℝ)) * μ k

private lemma scaled_B {n : ℕ} (hn : 1 ≤ n) (μ : ℕ → ℝ) :
    scaled n μ = (n:ℝ) * (n+1) * B n μ := by
  rw [scaled, B, mul_add _ 1 _, mul_one, mul_left_comm _ 2,
    Finset.mul_sum _ _ ((n:ℝ) * (n+1))]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [h]
  field_simp

/-- The difference of two successive scaled polynomials is twice the
unnormalized Fejér average at the new index. -/
private lemma scaled_step {n : ℕ} (hn : 1 ≤ n) (μ : ℕ → ℝ) :
    scaled (n+1) μ = scaled n μ + 2 * triangle (n+1) μ := by
  have extend : (∑ k ∈ Finset.Ico 1 (n+1), ((n:ℝ) - k) * (n+1 - (k:ℝ)) * μ k) =
      ∑ k ∈ Finset.Ico 1 n, ((n:ℝ) - k) * (n+1 - (k:ℝ)) * μ k := by
    rw [Finset.sum_Ico_succ_top hn]
    simp
  have delta : (∑ k ∈ Finset.Ico 1 (n+1),
        ((n:ℝ) + 1 - k) * (n+1+1 - (k:ℝ)) * μ k) =
      (∑ k ∈ Finset.Ico 1 n, ((n:ℝ) - k) * (n+1 - (k:ℝ)) * μ k) +
      2 * ∑ k ∈ Finset.Ico 1 (n+1), ((n:ℝ) + 1 - k) * μ k := by
    rw [← extend, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [scaled, scaled, triangle, Nat.cast_add, Nat.cast_one, delta]
  ring

private lemma scaled_bounds (μ : ℕ → ℝ)
    (htri : ∀ m : ℕ, 1 ≤ m → triangle m μ ∈ Set.Icc 0 (2 * (m:ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    scaled n μ ∈ Set.Icc 2 (2 * ((n:ℝ)*(n+1)) - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [scaled]
  | succ n hn ih =>
    have ht := htri (n+1) (by omega)
    rw [scaled_step hn]
    simp only [Set.mem_Icc, Nat.cast_add, Nat.cast_one] at ih ht ⊢
    constructor <;> linarith

/-- Keeping the exact first Fejér term improves the two endpoints. -/
lemma B_bound_refined {μ : ℕ → ℝ}
    (htri : ∀ m : ℕ, 1 ≤ m → triangle m μ ∈ Set.Icc 0 (2 * (m:ℝ)))
    {n : ℕ} (hn : 1 ≤ n) : |1 - B n μ| ≤ 1 - 2/((n:ℝ)*(n+1)) := by
  have hs := scaled_bounds μ htri hn
  rw [scaled_B hn, Set.mem_Icc] at hs
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (n:ℝ) * (n+1) := by positivity
  have hl : 2/((n:ℝ)*(n+1)) ≤ B n μ :=
    (div_le_iff₀ hden).mpr (by linarith [hs.1])
  have hu : 2/((n:ℝ)*(n+1)) ≤ 2 - B n μ :=
    (div_le_iff₀ hden).mpr (by linarith [hs.2])
  rw [abs_le]
  constructor <;> linarith

lemma B_bound {μ : ℕ → ℝ}
    (htri : ∀ m : ℕ, 1 ≤ m → triangle m μ ∈ Set.Icc 0 (2 * (m:ℝ)))
    {n : ℕ} (hn : 1 ≤ n) : |1 - B n μ| ≤ 1 :=
  (B_bound_refined htri hn).trans (sub_le_self _ (by positivity))

end FilterProof

/-- The normalized outer integral extracts the finite coefficients at the
displayed radius. Its value lies between zero and two. -/
theorem filter_eval {M : ℂ → ℂ} {μ : ℕ → ℝ} (hex : Expansion M μ)
    (hb : ∀ k, |μ k| ≤ 1) (hp : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (M z).re)
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → (M r).re ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    outer n M = B n μ ∧ |1 - B n μ| ≤ 1 :=
  ⟨FilterProof.outer_eq hex hb hn,
    FilterProof.B_bound (fun _ hm => FilterProof.triangle_bound hex hb hp hu hm) (by omega)⟩

end Hypercubic
