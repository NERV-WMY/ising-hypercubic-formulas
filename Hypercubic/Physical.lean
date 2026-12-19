import Hypercubic.Base

/-!
The spin sum uses all positive coordinate bonds, including the periodic
seams. For side at least three each ordinary nearest-neighbor bond occurs
once. The pressure is the natural logarithm of that sum per spin.
-/

noncomputable section
variable {D : ℕ}

namespace Hypercubic
open Finset

variable {N : ℕ} [NeZero N]

lemma card_site (N : ℕ) [NeZero N] : Fintype.card (Site D N) = N^D := by
  unfold Site
  rw [Fintype.card_pi_const, ZMod.card]

def downCount (σ : Config D N) : ℕ := #{v | σ v = true}

lemma mono_eq_pow (σ : Config D N) (z : ℂ) : mono z σ = z ^ downCount σ := by
  unfold mono downCount
  rw [← Finset.prod_filter, Finset.prod_const]

/-- The real fugacity specialization of the disagreement sum. -/
def partition (D N : ℕ) [NeZero N] (q r : ℝ) : ℝ :=
  ∑ σ : Config D N, weight q σ * r ^ downCount σ

theorem phi_real (N : ℕ) [NeZero N] (q r : ℝ) :
    phi D N q (r : ℂ) = (partition D N q r : ℂ) := by
  simp only [phi, partition, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, mono_eq_pow]

theorem phi_zero (N : ℕ) [NeZero N] (q : ℝ) : phi D N q 0 = 1 := by
  unfold phi
  rw [Fintype.sum_eq_single (fun _ => false)]
  · simp [weight, mono, bond]
  · intro σ hσ
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hσ
    have hz : mono 0 σ = 0 := Finset.prod_eq_zero (mem_univ v) (by simpa using hv)
    rw [hz, mul_zero]

lemma weight_nonneg (q : ℝ) (hq : 0 ≤ q) (σ : Config D N) : 0 ≤ weight q σ := by
  refine prod_nonneg fun v _ => prod_nonneg fun d _ => ?_
  unfold bond
  split <;> positivity

theorem partition_pos (N : ℕ) [NeZero N] (q : ℝ) (hq : 0 ≤ q) (r : ℝ) (hr : 0 ≤ r) :
    0 < partition D N q r := by
  refine sum_pos' (fun σ _ => mul_nonneg (weight_nonneg q hq σ) (pow_nonneg hr _))
    ⟨fun _ => false, mem_univ _, ?_⟩
  simp [weight, bond, downCount]

theorem norm_phi_one (N : ℕ) [NeZero N] (q : ℝ) (hq : 0 < q) :
    ‖phi D N q 1‖ = partition D N q 1 := by
  rw [← Complex.ofReal_one, phi_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (partition_pos (D := D) N q hq.le 1 zero_le_one)]

theorem mag_real_le (N : ℕ) [NeZero N] (q : ℝ) (hq : 0 < q) (r : ℝ) (hr : 0 ≤ r) :
    (mag D N q r).re ≤ 1 := by
  let a (σ : Config D N) := weight q σ * r ^ downCount σ
  have hm : marked D N q r = ((∑ σ : Config D N, sign (σ 0) * a σ : ℝ) : ℂ) := by
    simp only [marked, a, mono_eq_pow, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [mag, hm, phi_real, ← Complex.ofReal_div, Complex.ofReal_re,
    div_le_one (partition_pos (D := D) N q hq.le r hr)]
  apply sum_le_sum
  intro σ _
  have hsign : sign (σ 0) ≤ 1 := by unfold sign; split <;> norm_num
  exact mul_le_of_le_one_left (mul_nonneg (weight_nonneg q hq.le σ) (pow_nonneg hr _)) hsign

/-- The physical zero-field partition sum with spins `+1` and `-1`. -/
def spinSum (D N : ℕ) [NeZero N] (K : ℝ) : ℝ :=
  ∑ σ : Config D N, Real.exp (K * ∑ v : Site D N, ∑ d : Fin D,
    sign (σ v) * sign (σ (v + step N d)))

def periodicPressure (D : ℕ) (K : ℝ) (N : ℕ) : ℝ :=
  if h : N = 0 then 0 else
    have : NeZero N := ⟨h⟩
    Real.log (spinSum D N K) / (N : ℝ)^D

private lemma bond_exp (K : ℝ) (a b : Bool) :
    Real.exp (K * (sign a * sign b)) = Real.exp K * bond (Real.exp (-2*K)) a b := by
  cases a <;> cases b <;> simp [sign, bond, ← Real.exp_add] <;> ring_nf

private lemma weight_exp (K : ℝ) (σ : Config D N) :
    Real.exp (K * ∑ v : Site D N, ∑ d : Fin D, sign (σ v) * sign (σ (v + step N d))) =
      Real.exp (D*K*(N : ℝ)^D) * weight (Real.exp (-2*K)) σ := by
  simp only [Finset.mul_sum, Real.exp_sum, bond_exp, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, card_site, weight]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem spinSum_eq (N : ℕ) [NeZero N] (K : ℝ) :
    spinSum D N K = Real.exp (D*K*(N : ℝ)^D) * partition D N (Real.exp (-2*K)) 1 := by
  simp only [spinSum, weight_exp, partition, one_pow, mul_one]
  rw [← Finset.mul_sum]

theorem periodic_eq (N : ℕ) [NeZero N] (K : ℝ) :
    periodicPressure D K N = D*K + Real.log (partition D N (Real.exp (-2*K)) 1) / (N : ℝ)^D := by
  have hp := partition_pos (D := D) N _ (Real.exp_pos (-2*K)).le 1 zero_le_one
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [periodicPressure, dif_neg (NeZero.ne N)]
  change Real.log (spinSum D N K) / (N : ℝ)^D = _
  rw [spinSum_eq,
    Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

end Hypercubic
