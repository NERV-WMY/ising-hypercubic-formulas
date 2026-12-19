import Hypercubic.Filter

/-!
The field parameter enters the finite cosine polynomial. The function M
is always sampled on the circle of radius rₙ = 1 - 1/(2n).
-/

noncomputable section
namespace Hypercubic
open FilterProof MeasureTheory

def fieldKernel (n : ℕ) (ρ t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Ico 1 n, h n k * (ρ / radius n)^k * Real.cos (k*t)

def fieldOuter (n : ℕ) (ρ : ℝ) (M : ℂ → ℂ) : ℝ :=
  (∫ t in (0:ℝ)..2*Real.pi, fieldKernel n ρ t *
    (M ((radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ)))).re) / (2*Real.pi)

private lemma field_radius_mem {n : ℕ} (hn : 2 ≤ n) : radius n ∈ Set.Ioo (0:ℝ) 1 := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold radius
  exact ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)),
    sub_lt_self _ (by positivity)⟩

variable {M : ℂ → ℂ} {μ : ℕ → ℝ}

theorem fieldOuter_integrable (he : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    IntervalIntegrable (fun t : ℝ => fieldKernel n ρ t *
      (M ((radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ)))).re) volume 0 (2*Real.pi) := by
  obtain ⟨hr, hr'⟩ := field_radius_mem hn
  have hc : Continuous (fieldKernel n ρ) := by
    unfold fieldKernel
    fun_prop
  exact (hc.mul (radial_continuous he hb hr.le hr')).intervalIntegrable _ _

/-- Each positive mode contributes μₖ rₙᵏ, so the kernel leaves μₖ ρᵏ
after cancellation. The extraction holds for every real ρ. -/
theorem fieldOuter_eq (he : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) :
    fieldOuter n ρ M = B n (fun k => μ k * ρ^k) := by
  obtain ⟨hr, hr'⟩ := field_radius_mem hn
  change mean (fun t => (1 + 2 * ∑ k ∈ Finset.Ico 1 n,
    h n k * (ρ / radius n)^k * mode k t) * radial M (radius n) t) = _
  rw [mean_polynomial he hb hr.le hr' n 1 (fun k => h n k * (ρ / radius n)^k), B]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  rw [div_pow, mul_assoc, mul_left_comm (ρ ^ k / _), div_mul_cancel₀ _ (pow_pos hr k).ne']

end Hypercubic
