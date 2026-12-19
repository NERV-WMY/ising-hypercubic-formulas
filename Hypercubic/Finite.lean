import Hypercubic.Angle
import Hypercubic.Field
import Hypercubic.Moments
import Hypercubic.Filter
import Hypercubic.Cesaro

/-! The radial parameter can reach one before passing to the bulk limit. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Filter Topology

variable {N : ℕ} [NeZero N] {q : ℝ}

theorem has_spectrum (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) :
    Nonempty (Spectrum D N q) :=
  spectrum_of_polynomial (Q D N q) (eval_Q (D := D) N q) (degree_Q (D := D) N q) (phi_zero (D := D) N q)
    (fun _ hz => phi_ne (D := D) N hq.le hu hz) (mag_deriv (D := D) N q)

theorem has_moments (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) :
    ∃ μ, Expansion (mag D N q) μ ∧ ∀ k, |μ k| ≤ 1 := by
  obtain ⟨s⟩ := has_spectrum (D := D) N hq hu
  exact ⟨_, s.expansion, s.moments_le⟩

theorem angular_eq (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    {μ : ℕ → ℝ} (he : Expansion (mag D N q) μ) (hb : ∀ k, |μ k| ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    outer n (ratio D N q) = B n μ ∧ |1 - B n μ| ≤ 1 := by
  obtain ⟨s⟩ := has_spectrum (D := D) N hq hu
  rw [ratio_eq (D := D) N hq hu]
  exact filter_eval he hb s.nonneg (fun r hr _ => mag_real_le (D := D) N q hq r hr) hn

theorem denominator (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    innerAngle D N q ((radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ))) false ≠ 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ radius n := by
    unfold radius
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hz : ‖(radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ))‖ < 1 := by
    change ‖(radius n:ℂ) * FilterProof.unitPt t‖ < 1
    rw [FilterProof.norm_radialPt hr t]
    unfold radius
    exact sub_lt_self _ (by positivity)
  rw [inner_eq (D := D) N hq hu, if_neg Bool.false_ne_true]
  exact mul_ne_zero (by exact_mod_cast (show (2:ℝ) * Real.pi ≠ 0 by positivity))
    (phi_ne (D := D) N hq.le hu hz)

theorem damped_bound_refined (s : Spectrum D N q) (hq : 0 < q) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (n : ℕ) (hn : 2 ≤ n) : |1 - B n (fun k => s.moments k * r^k)| ≤ 1 - 2/((n:ℝ)*(n+1)) := by
  have hz (z : ℂ) (h : ‖z‖ < 1) : ‖(r:ℂ)*z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr') h
  have he : Expansion (fun z => mag D N q (r*z)) (fun k => s.moments k * r^k) := by
    intro z hz'
    refine (s.expansion _ (hz z hz')).congr_fun ?_
    intro k
    rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, mul_assoc]
  apply FilterProof.B_bound_refined _ (by omega : 1 ≤ n)
  intro m hm
  refine FilterProof.triangle_bound he ?_ (fun z h => s.nonneg _ (hz z h)) ?_ hm
  · intro k
    rw [abs_mul, abs_pow, abs_of_nonneg hr]
    exact mul_le_one₀ (s.moments_le k) (by positivity) (pow_le_one₀ hr hr')
  · intro t ht _
    rw [← Complex.ofReal_mul]
    exact mag_real_le (D := D) N q hq _ (mul_nonneg hr ht)

theorem damped_bound (s : Spectrum D N q) (hq : 0 < q) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (n : ℕ) (hn : 2 ≤ n) : |1 - B n (fun k => s.moments k * r^k)| ≤ 1 :=
  (damped_bound_refined s hq hr hr' n hn).trans (sub_le_self _ (by positivity))

end Hypercubic
