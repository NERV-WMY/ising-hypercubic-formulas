import Hypercubic.Angle
import Hypercubic.Physical

/-!
Exact quadrature for the periodic channel product. Outgoing waves contribute
only positive frequencies and incoming waves only negative ones. For each
sign the sum of all available powers of two is below the grid size.
-/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
namespace Grid
open Finset

private def mode (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))

private lemma grid_mode {L : ℕ} {k : ℤ} (hk : k ≠ 0) (hlt : k.natAbs < L) :
    (∑ m ∈ range L, mode k (2 * Real.pi * m / L)) = 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / L)
  have hp : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L (by omega)
  have hn : ζ ^ k ≠ 1 := fun he => hk
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hp.zpow_eq_one_iff_dvd k).mp he)
      (by simpa using hlt))
  have hz : (ζ ^ k) ^ L = 1 := by
    rw [← zpow_natCast, ← zpow_mul, hp.zpow_eq_one_iff_dvd]
    exact dvd_mul_left _ _
  have hw (m : ℕ) : mode k (2 * Real.pi * m / L) = (ζ^k)^m := by
    unfold mode ζ
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [hw]
  rw [geom_sum_eq hn, hz]
  simp

private lemma integral_mode {k : ℤ} (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, mode k t) = 0 := by
  have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  unfold mode
  rw [integral_exp_mul_complex hc]
  have he : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- Finite sums of modes supported in the integer interval from -a to b. -/
private inductive Band (a b : ℕ) : (ℝ → ℂ) → Prop
  | tone (c : ℂ) (k : ℤ) (hl : -(a : ℤ) ≤ k) (hu : k ≤ b) :
      Band a b (fun t => c * mode k t)
  | add {f g : ℝ → ℂ} (hf : Band a b f) (hg : Band a b g) :
      Band a b (fun t => f t + g t)

variable {a b c d L : ℕ} {f g : ℝ → ℂ}

private lemma Band.const (z : ℂ) : Band a b (fun _ => z) := by
  simpa [mode] using Band.tone (a := a) (b := b) z 0 (by omega) (by omega)

private lemma Band.continuous (hf : Band a b f) : Continuous f := by
  induction hf with
  | tone => unfold mode; fun_prop
  | add _ _ ih ig => exact ih.add ig

private lemma Band.mul (hf : Band a b f) (hg : Band c d g) :
    Band (a+c) (b+d) (fun t => f t * g t) := by
  induction hf with
  | tone x k hl hu =>
    induction hg with
    | tone y j hl' hu' =>
      have hm (t : ℝ) : x * mode k t * (y * mode j t) = x*y * mode (k+j) t := by
        simp only [mode, Int.cast_add, mul_add, add_mul, Complex.exp_add]
        ring
      simp_rw [hm]
      exact Band.tone _ _ (by omega) (by omega)
    | add _ _ ih ig =>
      simp_rw [mul_add]
      exact ih.add ig
  | add _ _ ih ig =>
    simp_rw [add_mul]
    exact ih.add ig

private lemma Band.prod {ι : Type*} (s : Finset ι) (l u : ι → ℕ) (F : ι → ℝ → ℂ)
    (hF : ∀ i, Band (l i) (u i) (F i)) :
    Band (∑ i ∈ s, l i) (∑ i ∈ s, u i) (fun t => ∏ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty]; exact Band.const _
  | @insert i s hi ih =>
    simp only [sum_insert hi, prod_insert hi]
    exact (hF i).mul ih

private lemma Band.quadrature (hf : Band a b f) (ha : a < L) (hb : b < L) :
    (2 * Real.pi : ℂ) * (∑ m ∈ range L, f (2 * Real.pi * m / L)) =
      L * (∫ t in (0 : ℝ)..2 * Real.pi, f t) := by
  induction hf with
  | tone z k hl hu =>
    by_cases hk : k = 0
    · subst k
      simp [mode, intervalIntegral.integral_const, Complex.real_smul]
      ring
    rw [← Finset.mul_sum, grid_mode hk (by omega), intervalIntegral.integral_const_mul,
      integral_mode hk]
    simp
  | add hf hg ih ig =>
    rw [sum_add_distrib, intervalIntegral.integral_add
      (hf.continuous.intervalIntegrable _ _) (hg.continuous.intervalIntegrable _ _),
      mul_add, mul_add, ih, ig]

variable {N : ℕ}

-- The direction and base-N digits give a bijection onto the complete band.
private lemma outgoing_lt (N : ℕ) [NeZero N] :
    (∑ v : Site D N, ∑ d : Fin D, 2 ^ freq v d) < (2 : ℕ)^(D*N^D) := by
  let f : Site D N × Fin D → Fin (D*N^D) := fun e => ⟨freq e.1 e.2, freq_lt e.1 e.2⟩
  have hbi : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => freq_injective (D := D) N (congrArg Fin.val h), ?_⟩
    rw [Fintype.card_prod, card_site, Fintype.card_fin, Fintype.card_fin, mul_comm]
  calc
    _ = ∑ e : Site D N × Fin D, (2 : ℕ) ^ freq e.1 e.2 := (Fintype.sum_prod_type _).symm
    _ = ∑ i ∈ range (D*N^D), (2 : ℕ)^i := by
      rw [sum_range]
      exact Fintype.sum_equiv (Equiv.ofBijective f hbi) _ _ (fun _ => rfl)
    _ < _ := by
      rw [Nat.geomSum_eq le_rfl, show 2 - 1 = (1 : ℕ) by rfl, Nat.div_one]
      exact Nat.sub_lt (by positivity) (by decide)

-- Each incoming bond is the outgoing bond from the translated vertex.
private lemma incoming_lt (N : ℕ) [NeZero N] :
    (∑ v : Site D N, ∑ d : Fin D, 2 ^ freq (v - step N d) d) < (2 : ℕ)^(D*N^D) := by
  refine lt_of_eq_of_lt ?_ (outgoing_lt (D := D) N)
  rw [sum_comm, sum_comm (s := univ (α := Site D N))]
  refine sum_congr rfl (fun d _ => ?_)
  exact Fintype.sum_equiv (Equiv.subRight (step N d)) _ _ (fun _ => rfl)

private lemma channel_band (q : ℝ) (v : Site D N) :
    Band (∑ d, 2 ^ freq (v - step N d) d) (∑ d, 2 ^ freq v d) (channel q v) := by
  unfold channel
  apply Band.prod
  intro d
  let i := freq v d
  let j := freq (v - step N d) d
  let r : ℂ := Real.sqrt (1-q^2)
  have hp : Band 0 (2^i) (fun t => (q : ℂ) + r * wave i t) := by
    apply Band.add (Band.const _)
    simpa [wave, mode] using Band.tone (a := 0) (b := 2^i) r (2^i)
      (by simp) (by simp)
  have hn : Band (2^j) 0 (fun t => (q : ℂ) + r * wave j (-t)) := by
    apply Band.add (Band.const _)
    simpa [wave, mode, neg_mul] using Band.tone (a := 2^j) (b := 0) r (-(2^j))
      (by simp) (by simp)
  simpa only [zero_add, add_zero] using hp.mul hn

end Grid

open Grid in
/-- A site fugacity changes the coefficients but leaves every frequency bound
unchanged. The grid uses one binary digit for each positive coordinate bond. -/
theorem grid_sum_fugacity (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (z : ℂ) :
    (∑ m ∈ Finset.range (2^(D*N^D)), ∏ v : Site D N,
      (1 + z * channel q v (2 * Real.pi * m / (2 : ℝ)^(D*N^D)))) =
      (2 : ℂ)^(D*N^D) * phi D N q z := by
  have hF := Band.prod Finset.univ
    (fun v : Site D N => ∑ d, 2 ^ freq (v - step N d) d)
    (fun v : Site D N => ∑ d, 2 ^ freq v d)
    (fun v t => 1 + z * channel q v t)
    (fun v => Band.add (Band.const _) (by
      simpa only [zero_add] using (Band.const (a := 0) (b := 0) z).mul (channel_band q v)))
  have hQ := hF.quadrature (incoming_lt (D := D) N) (outgoing_lt (D := D) N)
  have hI := inner_eq (D := D) N hq hu z false
  simp only [innerAngle, Bool.false_eq_true, false_and, ↓reduceIte, one_mul] at hI
  rw [hI, mul_left_comm] at hQ
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using mul_left_cancel₀ hπ hQ

/-- Specialization to zero field. -/
theorem grid_sum (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) :
    (∑ m ∈ Finset.range (2^(D*N^D)), ∏ v : Site D N,
      (1 + channel q v (2 * Real.pi * m / (2 : ℝ)^(D*N^D)))) =
      (2 : ℂ)^(D*N^D) * phi D N q 1 := by
  simpa only [one_mul] using grid_sum_fugacity (D := D) N hq hu 1

end Hypercubic
