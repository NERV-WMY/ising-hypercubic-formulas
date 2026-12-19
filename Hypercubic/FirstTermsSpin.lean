import Hypercubic.Local
import Hypercubic.Field
import Hypercubic.Disk

/-!
After one flip the first moment is the all-plus value of a local observable.
The second moment is its derivative at zero, determined by the 2D+1 possible
single flips in its support. All configurations away from these sites cancel
in the normalized expectation.
-/

noncomputable section
namespace Hypercubic.First
open Finset hiding expect
open Locality Filter
open scoped Topology

variable {D N : ℕ} [NeZero N] {q : ℝ}

private def plus : State D := fun _ => false

private lemma expect_at_zero (N : ℕ) [NeZero N] (q : ℝ) (f : Test D) :
    expect N q f 0 = f plus := by
  unfold expect
  rw [phi_zero, div_one, Fintype.sum_eq_single (fun _ => false)]
  · simp [weight, bond, mono]
    rfl
  · intro σ hσ
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hσ
    have hz : mono 0 σ = 0 := Finset.prod_eq_zero (mem_univ v) (by simpa using hv)
    rw [hz, mul_zero, mul_zero]

private lemma diff_expect (N : ℕ) [NeZero N] (q : ℝ) (f : Test D) :
    DifferentiableAt ℂ (expect N q f) 0 := by
  unfold expect
  refine DifferentiableAt.div ?_ ?_ (by rw [phi_zero]; exact one_ne_zero)
  · simp_rw [mono_eq_pow]
    fun_prop
  · change DifferentiableAt ℂ (fun z => phi D N q z) 0
    simp_rw [← eval_Q]
    fun_prop

private lemma next_plus (q : ℝ) (x : Point D) (f : Test D) :
    nextTest q x f plus = ((q : ℂ)^2)^D * f (flipSite x plus) := by
  simp only [nextTest, plus, factor, Bool.false_eq_true, if_false,
    prod_const, card_univ, Fintype.card_fin, Complex.ofReal_pow, Complex.ofReal_mul]
  rw [sq]

private lemma deriv_at_empty (N : ℕ) [NeZero N] (q : ℝ) (f : Test D)
    (hf : Supported ∅ f) : HasDerivAt (expect N q f) 0 0 := by
  have he : ∀ σ : Config D N, f (liftState σ) = f plus := fun σ => hf _ _ (by simp)
  have hc : ContinuousAt (fun z => phi D N q z) 0 := by simp_rw [← eval_Q]; fun_prop
  apply (hasDerivAt_const (0 : ℂ) (f plus)).congr_of_eventuallyEq
  filter_upwards [hc.eventually_ne (by rw [phi_zero]; exact one_ne_zero)] with z hz
  simp only [expect, he, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ _ hz

private lemma deriv_at_plus (hN : 3 ≤ N) (hq : 0 < q) (s : Finset (Point D)) (f : Test D)
    (hs : Fits N 2 s) (hf : Supported s f) :
    HasDerivAt (expect N q f)
      (((q : ℂ)^2)^D * ∑ x ∈ s, (f (flipSite x plus) - f plus)) 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using deriv_at_empty N q f hf
  | @insert x s hx ih =>
      let g : Test D := fun σ => f (Function.update σ x false)
      have hg : Supported s g := by
        intro σ τ hστ
        apply hf
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · simp
        · simp [Function.update_apply, hστ y hy]
      let t := f - g
      have ht : Supported (insert x s) t := by
        intro σ τ hστ
        simp only [t, Pi.sub_apply, hf _ _ hστ,
          hg σ τ (fun y hy => hστ y (mem_insert_of_mem hy))]
      have ht₀ : ∀ σ : State D, σ x = false → t σ = 0 := by
        intro σ hσ
        simp [t, g, ← hσ]
      have de : expect N q f = expect N q t + expect N q g := by
        funext z
        simp only [expect, t, Pi.add_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
          sub_div, sub_add_cancel]
      have hv : t (flipSite x plus) = f (flipSite x plus) - f plus := by
        have : Function.update (flipSite x plus) x false = plus :=
          Function.update_eq_iff.mpr ⟨rfl, fun y hy => by simp [flipSite, hy]⟩
        simp only [t, g, Pi.sub_apply, this]
      have hd : HasDerivAt (expect N q t)
          (((q : ℂ)^2)^D * (f (flipSite x plus) - f plus)) 0 := by
        rw [expect_flip hN hq ht (mem_insert_self x s) hs le_rfl ht₀]
        simpa only [id_eq, one_mul, zero_mul, add_zero, expect_at_zero, next_plus, hv] using
          (hasDerivAt_id (0 : ℂ)).mul (diff_expect N q (nextTest q x t)).hasDerivAt
      have he : (∑ y ∈ s, (f (flipSite y plus) - f plus)) =
          ∑ y ∈ s, (g (flipSite y plus) - g plus) := by
        apply sum_congr rfl
        intro y hy
        have hxy : x ≠ y := by rintro rfl; exact hx hy
        have hu : Function.update (flipSite y plus) x false = flipSite y plus :=
          Function.update_eq_self_iff.mpr (by simp [flipSite, hxy, plus])
        have hp : Function.update plus x false = plus := Function.update_eq_self x plus
        simp only [g, hu, hp]
      rw [de, sum_insert hx, he, mul_add]
      exact hd.add (ih g (hs.mono (subset_insert _ _)) hg)

private lemma extract {M G : ℂ → ℂ} {μ : ℕ → ℝ} (he : Expansion M μ)
    (hG : DifferentiableAt ℂ G 0)
    (hMG : ∀ z : ℂ, ‖z‖ < 1 → (M z - 1) / 2 = z * G z) :
    (μ 1 : ℂ) = G 0 ∧ (μ 2 : ℂ) = deriv G 0 := by
  let d : ℕ → ℂ := fun k => if k = 0 then 0 else (μ k : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ d
  have hp : HasFPowerSeriesAt (id * G) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    apply (hasSum_nat_add_iff' 1).mp
    simpa [p, d, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, hMG z hz']
      using he z hz'
  have hs : dslope (id * G) 0 = G := by
    funext z
    by_cases hz : z = 0
    · subst z
      rw [dslope_same, ((hasDerivAt_id (0 : ℂ)).mul hG.hasDerivAt).deriv]
      simp
    · rw [dslope_of_ne _ hz]
      simp [slope, hz]
  have hp' := hp.has_fpower_series_dslope_fslope
  rw [hs] at hp'
  have hc : p.fslope.coeff 0 = G 0 := hp'.coeff_zero 1
  have hd : p.fslope.coeff 1 = deriv G 0 := hp'.deriv.symm
  simpa [p, d, FormalMultilinearSeries.coeff_fslope, FormalMultilinearSeries.coeff_ofScalars]
    using And.intro hc hd

private def down : Test D := fun σ => if σ 0 then -1 else 0

private lemma down_support : Supported {0} (down (D := D)) := by
  intro σ τ he
  simp only [down, he 0 (mem_singleton_self _)]

omit [NeZero N] in
private lemma fits_single (hN : 3 ≤ N) : Fits N 3 {(0 : Point D)} := by
  intro x hx y hy i
  rw [mem_singleton] at hx hy
  subst x y
  omega

private lemma gains_power (hN : 3 ≤ N) (hq : 0 < q) (z : ℂ) (hz : phi D N q z ≠ 0) :
    (mag D N q z - 1) / 2 = z * expect N q (nextTest q 0 (down (D := D))) z := by
  have hflip := expect_flip hN hq (down_support (D := D)) (mem_singleton_self _) (fits_single hN)
    (by decide) (by intro σ h; simp [down, h])
  rw [← show expect N q (down (D := D)) z = z * expect N q (nextTest q 0 (down (D := D))) z from congrFun hflip z]
  have he (σ : Config D N) : down (liftState σ) = ((sign (σ 0) : ℂ) - 1) / 2 := by
    have hp : project N (0 : Point D) = 0 := by ext i; simp [project]
    simp only [down, liftState, hp]
    cases σ 0 <;> norm_num [sign]
  unfold mag expect
  simp only [he, div_mul_eq_mul_div, sub_mul, one_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
  unfold marked phi at *
  field_simp

private lemma unit_ne (e : Fin D) : unitStep e ≠ 0 := by
  intro he
  simpa [unitStep] using congrFun he e

private lemma unit_eq (d e : Fin D) : unitStep d = unitStep e ↔ d = e := by
  refine ⟨fun h => ?_, fun he => congrArg _ he⟩
  by_contra hn
  simpa [unitStep, hn] using congrFun h d

private lemma neg_unit_ne (d e : Fin D) : -unitStep d ≠ unitStep e := by
  intro h
  have he := congrFun h d
  simp only [Pi.neg_apply, unitStep, if_true] at he
  split at he <;> omega

private lemma origin_not_neighbor : (0 : Point D) ∉ neighbors (0 : Point D) := by
  simp [neighbors, unit_ne]

private lemma neighbor_count : (neighbors (0 : Point D)).card = 2*D := by
  have hd : Disjoint (univ.image (unitStep (D := D))) (univ.image fun d : Fin D => -unitStep d) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    obtain ⟨d, _, he⟩ := mem_image.mp hy
    exact neg_unit_ne d e he
  have hp : Function.Injective (unitStep (D := D)) := fun _ _ h => (unit_eq _ _).mp h
  have hm : Function.Injective (fun d : Fin D => -unitStep d) := fun _ _ h => hp (neg_injective h)
  simp only [neighbors, zero_add, zero_sub, card_union_of_disjoint hd,
    card_image_of_injective _ hp, card_image_of_injective _ hm, card_univ, Fintype.card_fin, two_mul]

private lemma neighbor_value {q : ℝ} (hq : 0 < q) (x : Point D) (hx : x ∈ neighbors (0 : Point D)) :
    nextTest q 0 down (flipSite x plus) = -((q : ℂ)^2)^(D-1) := by
  have h0 : 0 ≠ x := fun he => origin_not_neighbor (he.symm ▸ hx)
  have hw : ∃ e, unitStep e = x ∨ -unitStep e = x := by
    simpa [neighbors, exists_or] using hx
  have he : ∀ d e : Fin D, unitStep d ≠ -unitStep e := fun d e => (neg_unit_ne e d).symm
  simp only [nextTest, down, flipSite, h0, if_false, plus,
    Bool.false_eq_true, Bool.not_false, if_true, zero_add, zero_sub, factor]
  obtain ⟨e, he'⟩ := hw
  have hp : (∏ d : Fin D, (if d = e then (1:ℝ) else q*q)) = (q^2)^(D-1) := by
    rw [← prod_erase_mul _ _ (mem_univ e), if_pos rfl, mul_one]
    apply Eq.trans (b := ∏ _d ∈ (univ : Finset (Fin D)).erase e, q*q)
    · exact prod_congr rfl (fun _ hd => if_neg (mem_erase.mp hd).1)
    · rw [prod_const, card_erase_of_mem (mem_univ e), card_univ, Fintype.card_fin, sq]
  have ht (d : Fin D) :
      (if unitStep d = x then q⁻¹ else q) * (if -unitStep d = x then q⁻¹ else q) =
        if d = e then 1 else q*q := by
    rcases he' with rfl | rfl <;> by_cases hd : d = e <;>
      simp [neg_unit_ne, unit_eq, he, hd, hq.ne']
  have eqb (P : Prop) [Decidable P] : ((if P then true else false) = true) ↔ P := by
    by_cases h : P <;> simp [h]
  simp only [eqb, ht, hp, Complex.ofReal_pow, mul_neg, mul_one]

/-- The first two field moments on every torus of side at least three. -/
lemma first_two_moments [NeZero D] (hN : 3 ≤ N) (hq : 0 < q) (hu : q ≤ 1)
    {μ : ℕ → ℝ} (he : Expansion (mag D N q) μ) :
    μ 1 = -(q^2)^D ∧ μ 2 = (2*D+1)*(q^2)^(2*D) - 2*D*(q^2)^(2*D-1) := by
  let g := nextTest q 0 (down (D := D))
  have hg : Supported (insert 0 (neighbors (0 : Point D))) g := by
    simpa only [singleton_union] using (down_support (D := D)).next_test (mem_singleton_self _) q
  have hs : Fits N 2 (insert 0 (neighbors (0 : Point D))) := by
    simpa only [singleton_union] using (fits_single (D := D) hN).enlarge hN (mem_singleton_self _)
  have hplus : g plus = -((q : ℂ)^2)^D := by
    simp [g, next_plus, down, plus]
  have hcenter : g (flipSite 0 plus) = 0 := by
    simp [g, nextTest, plus]
  have hsum : (∑ y ∈ neighbors (0 : Point D), (g (flipSite y plus) - g plus)) =
      (2*(D:ℂ)) * (-((q : ℂ)^2)^(D-1) - g plus) := by
    calc
      _ = ∑ _y ∈ neighbors (0 : Point D), (-((q : ℂ)^2)^(D-1) - g plus) :=
        sum_congr rfl fun y hy => congrArg (· - g plus) (neighbor_value hq y hy)
      _ = _ := by rw [sum_const, neighbor_count, nsmul_eq_mul]; push_cast; rfl
  have hd : deriv (expect N q g) 0 =
      (2*D+1)*((q:ℂ)^2)^(2*D) - 2*D*((q:ℂ)^2)^(2*D-1) := by
    rw [(deriv_at_plus hN hq _ g hs hg).deriv, sum_insert origin_not_neighbor,
      hcenter, hsum, hplus]
    have hp : 2*D-1 = D + (D-1) := by have := NeZero.ne D; omega
    rw [hp, pow_add, two_mul D, pow_add]
    ring
  have ha := extract he (diff_expect N q g)
    (fun z hz => gains_power hN hq z (phi_ne (D := D) N hq.le hu hz))
  rw [expect_at_zero, hplus, hd] at ha
  exact_mod_cast ha

end Hypercubic.First
