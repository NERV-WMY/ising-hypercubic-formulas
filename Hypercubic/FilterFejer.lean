import Hypercubic.FilterFourier

/-!
For the Fejér estimate we keep the unnormalized square, so that both
elementary pointwise bounds are free of divisions. The damping parameter is
implemented by integration against the interior radial values of M.
-/

noncomputable section
namespace Hypercubic.FilterProof
open Real MeasureTheory Filter

def gram (m : ℕ) (t : ℝ) : ℝ :=
  Complex.normSq (∑ j ∈ Finset.range m, unitPt t ^ j)

def triangle (m : ℕ) (ν : ℕ → ℝ) : ℝ :=
  (m : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - k) * ν k

lemma gram_continuous (m : ℕ) : Continuous (gram m) := by
  unfold gram unitPt
  fun_prop

lemma gram_nonneg (m : ℕ) (t : ℝ) : 0 ≤ gram m t := Complex.normSq_nonneg _

private lemma gram_step (m : ℕ) (t : ℝ) :
    gram (m+1) t = gram m t + 1 + 2 * ∑ k ∈ Finset.Ico 1 (m+1), mode k t := by
  have he : ∑ j ∈ Finset.range m, unitPt t ^ (j+1) =
      (∑ j ∈ Finset.range m, unitPt t ^ j) * unitPt t := by
    rw [Finset.sum_mul]
    simp only [pow_succ]
  have hd : Complex.normSq (unitPt t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_unitPt, one_pow]
  have hre : (∑ j ∈ Finset.range m, unitPt t ^ (j+1)).re =
      ∑ k ∈ Finset.Ico 1 (m+1), mode k t := by
    rw [Complex.re_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [unitPt_pow_re, add_comm 1]
  rw [gram, Finset.sum_range_succ', pow_zero, Complex.normSq_add, map_one, map_one, mul_one,
    hre, he, Complex.normSq_mul, hd, mul_one, gram]

private lemma triangle_step {m : ℕ} (hm : 1 ≤ m) (ν : ℕ → ℝ) :
    triangle (m+1) ν = triangle m ν + 1 + 2 * ∑ k ∈ Finset.Ico 1 (m+1), ν k := by
  have he : (∑ k ∈ Finset.Ico 1 (m+1), ((m:ℝ) + 1 - (k:ℝ)) * ν k) =
      (∑ k ∈ Finset.Ico 1 m, ((m:ℝ) - (k:ℝ)) * ν k) +
      ∑ k ∈ Finset.Ico 1 (m+1), ν k := by
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm ν, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl (fun k _ => by ring)
    · ring
  rw [triangle, triangle, Nat.cast_add, Nat.cast_one, he]
  ring

lemma gram_triangle {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    gram m t = triangle m (fun k => mode k t) := by
  induction m, hm using Nat.le_induction with
  | base => simp [gram, triangle]
  | succ m hm ih => rw [gram_step, triangle_step hm, ih]

lemma gram_size (m : ℕ) (t : ℝ) : gram m t ≤ (m : ℝ)^2 := by
  rw [gram, Complex.normSq_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (by simp [norm_pow, norm_unitPt])

lemma gram_weighted (m : ℕ) (t : ℝ) : gram m t * Complex.normSq (1 - unitPt t) ≤ 4 := by
  rw [gram, ← Complex.normSq_mul, geom_sum_mul_neg, Complex.normSq_eq_norm_sq]
  have hnorm : ‖1 - unitPt t ^ m‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by norm_num [norm_pow, norm_unitPt])
  nlinarith [norm_nonneg (1 - unitPt t ^ m)]

private lemma denominator (a t : ℝ) :
    Complex.normSq (1 - (a : ℂ) * unitPt t) =
      (1-a)^2 + a * Complex.normSq (1 - unitPt t) := by
  have hu : Complex.normSq (unitPt t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_unitPt, one_pow]
  rw [Complex.normSq_sub, Complex.normSq_sub, map_one, Complex.normSq_mul,
    Complex.normSq_ofReal, hu, one_mul, one_mul, Complex.conj_re, Complex.conj_re,
    mul_comm (a : ℂ), Complex.re_mul_ofReal]
  ring

private lemma comparison_identity {x : ℝ} (hx : x ≠ 0) :
    x^2 * (1 - (1 - 2/x))^2 + (1 - 2/x) * 4 = 2 * x * (1 - (1 - 2/x)^2) := by
  field_simp
  ring

/-- Unnormalized Fejér majorization at the radius 1 - 2/m. -/
lemma gram_poisson {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    gram m t ≤ 2 * m * radial cayley (1 - 2 / m) t := by
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  let a := 1 - 2 / (m:ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hmr)
  have ha' : a < 1 := sub_lt_self _ (by positivity)
  have hd : 0 < Complex.normSq (1 - (a : ℂ) * unitPt t) := by
    apply Complex.normSq_pos.mpr
    apply sub_ne_zero.mpr
    intro h
    have hnorm := congrArg norm h
    rw [norm_one, norm_radialPt ha] at hnorm
    linarith
  rw [cayley_radial ha, ← mul_div_assoc, le_div_iff₀ hd, denominator, mul_add,
    mul_left_comm (gram m t) a]
  calc
    _ ≤ (m:ℝ)^2 * (1 - a)^2 + a * 4 :=
      add_le_add (mul_le_mul_of_nonneg_right (gram_size m t) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (gram_weighted m t) ha)
    _ = _ := comparison_identity (by linarith)

variable {M : ℂ → ℂ} {μ : ℕ → ℝ}

private lemma triangle_mean (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    triangle m (fun k => μ k * r^k) = mean (fun t => gram m t * radial M r t) := by
  simp_rw [gram_triangle hm, triangle]
  exact (mean_polynomial hex hb hr hr' m m (fun k => (m:ℝ) - k)).symm

lemma triangle_bound_damped (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    (hp : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (M z).re)
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → (M r).re ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    triangle m (fun k => μ k * r^k) ∈ Set.Icc 0 (2 * (m:ℝ)) := by
  rcases hm.eq_or_lt with h1 | h2
  · subst m
    norm_num [triangle]
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast h2
  let a := 1 - 2 / (m:ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hmr)
  have ha' : a < 1 := sub_lt_self _ (by positivity)
  have hc := radial_continuous hex hb hr hr'
  have hca := radial_continuous cayley_expansion (by simp) ha ha'
  have hpos (t : ℝ) : 0 ≤ radial M r t :=
    hp ((r : ℂ) * unitPt t) (by rwa [norm_radialPt hr])
  rw [triangle_mean hex hb hr hr' hm]
  refine ⟨mean_nonneg (fun t => mul_nonneg (gram_nonneg _ _) (hpos t)), ?_⟩
  calc
    _ ≤ mean (fun t => (2 * (m:ℝ)) * (radial cayley a t * radial M r t)) := by
      apply mean_mono ((gram_continuous m).mul hc) (continuous_const.mul (hca.mul hc))
      intro t
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gram_poisson h2 t) (hpos t)
    _ = (2 * (m:ℝ)) * (M ↑(a*r)).re := by
      rw [mean_mul, poisson_reproduce hex hb hr hr' ha ha']
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (hu _ (mul_nonneg ha hr) (mul_lt_one_of_nonneg_of_lt_one_left ha ha' hr'.le))

/-- Only a finite polynomial is taken to the radial endpoint. -/
lemma triangle_bound (hex : Expansion M μ) (hb : ∀ k, |μ k| ≤ 1)
    (hp : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (M z).re)
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → (M r).re ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) : triangle m μ ∈ Set.Icc 0 (2 * (m:ℝ)) := by
  have hc : Continuous (fun r : ℝ => triangle m (fun k => μ k * r^k)) := by
    unfold triangle
    fun_prop
  have hend : triangle m (fun k => μ k * (1 : ℝ)^k) = triangle m μ := by simp
  rw [← hend]
  apply isClosed_Icc.mem_of_tendsto
    (hc.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto)
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  exact triangle_bound_damped hex hb hp hu hr.1 hr.2 hm

end Hypercubic.FilterProof
