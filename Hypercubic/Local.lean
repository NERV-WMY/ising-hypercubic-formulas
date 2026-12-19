import Hypercubic.LocalSpin

/-!
Locality of the hypercubic magnetization. At each step of a fugacity expansion
we split an observable into a term independent of one spin and a term which
vanishes when that spin is plus. The exact flip identity in `LocalSpin` trades
one power of fugacity in the second term for adjoining that site's neighbors.
Its coordinate span increases to at most the larger of two and the previous
span plus one. This yields the strict threshold `k < N` on the hypercubic torus.
-/

noncomputable section
variable {D : ℕ}

namespace Hypercubic
namespace Locality

open Finset Filter
open scoped Topology

variable {N L : ℕ} [NeZero N] [NeZero L] {q : ℝ} {f g : Test D}

private lemma mono_zero {σ : Config D N} (h : σ ≠ fun _ => false) : mono 0 σ = 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (mem_univ v)
  simpa using hv

private lemma phi_zero (N : ℕ) [NeZero N] (q : ℝ) : phi D N q 0 = 1 := by
  unfold phi
  rw [Fintype.sum_eq_single (fun _ => false)]
  · simp [weight, mono, bond]
  · intro σ hσ
    rw [mono_zero hσ, mul_zero]

private lemma expect_zero (N : ℕ) [NeZero N] (q : ℝ) (f : Test D) :
    expect N q f 0 = f (fun _ => false) := by
  unfold expect
  rw [phi_zero, div_one, Fintype.sum_eq_single (fun _ => false)]
  · simp [weight, mono, bond]
    rfl
  · intro σ hσ
    rw [mono_zero hσ, mul_zero, mul_zero]

private lemma analytic_mono (σ : Config D N) : AnalyticAt ℂ (fun z => mono z σ) 0 := by
  apply Finset.analyticAt_fun_prod
  intro v _
  cases σ v <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

private lemma analytic_phi (N : ℕ) [NeZero N] (q : ℝ) : AnalyticAt ℂ (phi D N q) 0 := by
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact (analyticAt_const ..).fun_mul (analytic_mono σ)

private lemma analytic_expect (N : ℕ) [NeZero N] (q : ℝ) (f : Test D) :
    AnalyticAt ℂ (expect N q f) 0 := by
  refine AnalyticAt.fun_div ?_ (analytic_phi (D := D) N q) (by rw [phi_zero]; exact one_ne_zero)
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact (analyticAt_const ..).fun_mul ((analyticAt_const ..).fun_mul (analytic_mono σ))

/-- Difference of the same local observation on two periodic lattices. -/
def delta (N L : ℕ) [NeZero N] [NeZero L] (q : ℝ) (f : Test D) : ℂ → ℂ :=
  expect N q f - expect L q f

private lemma analytic_delta (N L : ℕ) [NeZero N] [NeZero L] (q : ℝ) (f : Test D) :
    AnalyticAt ℂ (delta N L q f) 0 :=
  (analytic_expect N q f).sub (analytic_expect L q f)

private lemma order_one (N L : ℕ) [NeZero N] [NeZero L] (q : ℝ) (f : Test D) :
    1 ≤ analyticOrderAt (delta N L q f) 0 := by
  rw [Order.one_le_iff_ne_zero, (analytic_delta N L q f).analyticOrderAt_ne_zero]
  simp [delta, expect_zero]

private lemma expect_empty (N : ℕ) [NeZero N] (q : ℝ) (hf : Supported ∅ f) :
    ∀ᶠ z in 𝓝 (0 : ℂ), expect N q f z = f (fun _ => false) := by
  have h : ∀ σ : Config D N, f (liftState σ) = f (fun _ => false) :=
    fun σ => hf _ _ (by simp)
  filter_upwards [(analytic_phi (D := D) N q).continuousAt.eventually_ne
    (by rw [phi_zero]; exact one_ne_zero)] with z hz
  simp only [expect, h, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ _ hz

private lemma order_empty (N L : ℕ) [NeZero N] [NeZero L] (q : ℝ) (hf : Supported ∅ f) :
    analyticOrderAt (delta N L q f) 0 = ⊤ := by
  apply analyticOrderAt_eq_top.mpr
  filter_upwards [expect_empty N q hf, expect_empty L q hf] with z hN hL
  simp [delta, hN, hL]

private lemma expect_add (N : ℕ) [NeZero N] (q : ℝ) (f g : Test D) :
    expect N q (f + g) = expect N q f + expect N q g := by
  funext z
  simp only [expect, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

private lemma delta_add (N L : ℕ) [NeZero N] [NeZero L] (q : ℝ) (f g : Test D) :
    delta N L q (f + g) = delta N L q f + delta N L q g := by
  unfold delta
  rw [expect_add, expect_add]
  abel

private lemma split_test {x : Point D} {s : Finset (Point D)} (hf : Supported (insert x s) f) :
    ∃ g t : Test D, f = g + t ∧ Supported s g ∧ Supported (insert x s) t ∧
      ∀ σ : State D, σ x = false → t σ = 0 := by
  let g : Test D := fun σ => f (Function.update σ x false)
  have hg : Supported s g := by
    intro σ τ hστ
    apply hf
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · simp [Function.update_apply, hστ y hy]
  refine ⟨g, f - g, by abel, hg, ?_, ?_⟩
  · intro σ τ hστ
    simp only [Pi.sub_apply, hf _ _ hστ,
      hg σ τ (fun y hy => hστ y (mem_insert_of_mem hy))]
  · intro σ hσ
    simp [g, ← hσ]

private lemma order_step (hN : 3 ≤ N) (hL : 3 ≤ L) (hq : 0 < q) {n : ℕ}
    (hn : 2 ≤ n+1) (hnN : n+1 ≤ N) (hnL : n+1 ≤ L)
    (ih : ∀ (s : Finset (Point D)) (f : Test D), Fits N n s → Fits L n s → Supported s f →
      (n : ℕ∞) ≤ analyticOrderAt (delta N L q f) 0)
    (s : Finset (Point D)) (f : Test D) (hsN : Fits N (n+1) s) (hsL : Fits L (n+1) s)
    (hf : Supported s f) :
    ((n+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (delta N L q f) 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
      rw [order_empty N L q hf]
      exact le_top
  | @insert x s _ ihs =>
      obtain ⟨g, t, rfl, hg, ht, ht₀⟩ := split_test hf
      rw [delta_add]
      refine le_trans (le_min (ihs g (hsN.mono (subset_insert _ _))
        (hsL.mono (subset_insert _ _)) hg) ?_) le_analyticOrderAt_add
      have hx : x ∈ insert x s := mem_insert_self _ _
      have hd : delta N L q t = id * delta N L q (nextTest q x t) := by
        unfold delta
        rw [expect_flip hN hq ht hx hsN hn ht₀, expect_flip hL hq ht hx hsL hn ht₀, mul_sub]
      rw [hd, analyticOrderAt_mul analyticAt_id (analytic_delta ..), analyticOrderAt_id,
        Nat.cast_succ, add_comm]
      exact add_le_add_right (ih _ _ (hsN.enlarge hnN hx) (hsL.enlarge hnL hx)
        (ht.next_test hx q)) _

lemma order_delta (hN : 3 ≤ N) (hL : 3 ≤ L) (hq : 0 < q) (n : ℕ)
    (hnN : n ≤ N) (hnL : n ≤ L) (s : Finset (Point D)) (f : Test D)
    (hsN : Fits N n s) (hsL : Fits L n s) (hf : Supported s f) :
    (n : ℕ∞) ≤ analyticOrderAt (delta N L q f) 0 := by
  induction n generalizing s f with
  | zero => simp
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        simpa using order_one N L q f
      exact order_step hN hL hq (by omega) hnN hnL (ih (by omega) (by omega))
        s f hsN hsL hf

def atOrigin : Test D := fun σ => (sign (σ 0) : ℂ)

lemma expect_origin (N : ℕ) [NeZero N] (q : ℝ) : expect N q (atOrigin (D := D)) = mag D N q := by
  have hp : project N (0 : Point D) = 0 := by ext i; simp [project]
  funext z
  simp only [expect, atOrigin, liftState, hp, mag, marked]

lemma order_mag (hN : 3 ≤ N) (hL : 3 ≤ L) (hq : 0 < q) (n : ℕ)
    (hnN : n ≤ N) (hnL : n ≤ L) :
    (n : ℕ∞) ≤ analyticOrderAt (mag D N q - mag D L q) 0 := by
  have hs (m : ℕ) (hm : n ≤ m) : Fits m n {(0 : Point D)} := by
    intro x hx y hy i
    simp only [mem_singleton] at hx hy
    subst x y
    omega
  have hf : Supported {(0 : Point D)} atOrigin := by
    intro σ τ hστ
    simp only [atOrigin, hστ _ (mem_singleton_self _)]
  simpa only [delta, expect_origin] using
    order_delta hN hL hq n hnN hnL {0} atOrigin (hs N hnN) (hs L hnL) hf

private lemma moment_of_order {M M' : ℂ → ℂ} {μ ν : ℕ → ℝ} (hu : Expansion M μ)
    (hv : Expansion M' ν) (ha : AnalyticAt ℂ (M - M') 0) {k : ℕ} (hk : 0 < k)
    (ho : ((k+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (M - M') 0) : μ k = ν k := by
  let d : ℕ → ℂ := fun j => if j = 0 then 0 else (μ j : ℂ) - ν j
  let F := (M - M') * (fun _ => (2 : ℂ)⁻¹)
  have hp : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ d) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    apply (hasSum_nat_add_iff' 1).mp
    convert (hu z hz').sub (hv z hz') using 1
    · funext j
      simp only [FormalMultilinearSeries.coeff_ofScalars, d, Nat.succ_ne_zero, if_false,
        smul_eq_mul]
      ring
    · simp [F, FormalMultilinearSeries.coeff_ofScalars, d]
      ring
  have hF : ((k+1 : ℕ) : ℕ∞) ≤ analyticOrderAt F 0 := by
    unfold F
    rw [analyticOrderAt_mul ha (analyticAt_const ..)]
    exact ho.trans le_self_add
  have h0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hp.analyticAt).mp
    hF k (Nat.lt_succ_self k)
  have he := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have hd : d k = 0 := by
    simpa [FormalMultilinearSeries.coeff_ofScalars, h0] using
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff k) he
  simpa [d, hk.ne', sub_eq_zero] using hd

end Locality

/-- Exact stabilization of all positive moments with index below both side lengths. -/
theorem local_moments {N L : ℕ} [NeZero N] [NeZero L] (hN : 3 ≤ N) (hL : 3 ≤ L)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {μ ν : ℕ → ℝ}
    (hu : Expansion (mag D N q) μ) (hv : Expansion (mag D L q) ν)
    {k : ℕ} (hk : 0 < k) (hkN : k < N) (hkL : k < L) : μ k = ν k := by
  have hqI : q ∈ Set.Ioc 0 1 := ⟨hq, hq1⟩
  have ha : AnalyticAt ℂ (mag D N q - mag D L q) 0 := by
    simpa only [Locality.delta, Locality.expect_origin] using
      Locality.analytic_delta N L q (Locality.atOrigin (D := D))
  exact Locality.moment_of_order hu hv ha hk (Locality.order_mag (D := D) hN hL hqI.1 (k+1) hkN hkL)

end Hypercubic
