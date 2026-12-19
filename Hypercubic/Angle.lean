import Hypercubic.Base

/-! Contraction of the binary waves in the two inner integrals.
The proof keeps both signs of the frequency and retains the unnormalized
interval length throughout. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic

private def character (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))

private def moment (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, f t * character k t

private lemma moment_zero (f : ℝ → ℂ) :
    moment f 0 = ∫ t in (0 : ℝ)..2 * Real.pi, f t := by
  simp [moment, character]

private lemma moment_one {k : ℤ} (hk : k ≠ 0) :
    moment (fun _ => 1) k = 0 := by
  have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  simp only [moment, character, one_mul]
  rw [integral_exp_mul_complex hc]
  have he : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I]
  simp

private lemma moment_pair {f : ℝ → ℂ} (hf : Continuous f)
    (a b c d : ℂ) (m k : ℤ) :
    moment (fun t =>
      (a + b * character m t) * (c + d * character (-m) t) * f t) k =
      (a*c + b*d) * moment f k + b*c * moment f (k+m) + a*d * moment f (k-m) := by
  have h (t : ℝ) :
      (a + b * character m t) * (c + d * character (-m) t) * f t * character k t =
        (a*c + b*d) * (f t * character k t) + b*c * (f t * character (k+m) t)
          + a*d * (f t * character (k-m) t) := by
    have hadd (j : ℤ) : character (k+j) t = character k t * character j t := by
      simp [character, mul_add, add_mul, Complex.exp_add]
    have hinv : character m t * character (-m) t = 1 := by
      simp [character, ← Complex.exp_add, neg_mul]
    rw [sub_eq_add_neg, hadd, hadd]
    linear_combination b*d*f t*character k t * hinv
  unfold moment
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  all_goals apply Continuous.intervalIntegrable; unfold character; fun_prop

-- Every earlier frequency is strictly below the next power of two. Adding
-- one pair preserves a strict cutoff at twice its frequency.
private theorem binary_mean {α : Type*} (idx : α → ℕ) (hi : Function.Injective idx)
    (a b c d : α → ℂ) (s : Finset α) :
    (∫ t in (0 : ℝ)..2 * Real.pi, ∏ i ∈ s,
        (a i + b i * wave (idx i) t) * (c i + d i * wave (idx i) (-t))) =
      (2 * Real.pi : ℂ) * ∏ i ∈ s, (a i * c i + b i * d i) := by
  classical
  let P (u : Finset α) (t : ℝ) : ℂ := ∏ i ∈ u,
    (a i + b i * wave (idx i) t) * (c i + d i * wave (idx i) (-t))
  suffices H : ∀ u : Finset α,
      moment (P u) 0 = (2 * Real.pi : ℂ) * ∏ i ∈ u, (a i * c i + b i * d i) ∧
      ∀ j : ℕ, (∀ i ∈ u, idx i < j) →
        ∀ k : ℤ, k ≤ -(2^j) ∨ 2^j ≤ k → moment (P u) k = 0 by
    simpa only [moment_zero] using (H s).1
  intro u
  induction u using Finset.induction_on_max_value idx with
  | empty =>
    constructor
    · simp [moment_zero, P, intervalIntegral.integral_const, Complex.real_smul]
    · intro j _ k hk
      have hj : (0 : ℤ) < 2^j := by positivity
      simpa only [P, Finset.prod_empty] using moment_one (k := k) (by omega)
  | insert i u hu hmax ih =>
    have hlt (x) (hx : x ∈ u) : idx x < idx i :=
      lt_of_le_of_ne (hmax x hx) (fun h => hu (hi h ▸ hx))
    have hcut := ih.2 (idx i) hlt
    have hc : Continuous (P u) := by unfold P wave; fun_prop
    have hp : P (insert i u) = fun t =>
        (a i + b i * character (2^idx i) t) *
        (c i + d i * character (-(2^idx i)) t) * P u t := by
      funext t
      simp [P, Finset.prod_insert hu, character, wave, neg_mul]
    rw [hp]
    constructor
    · rw [moment_pair hc, ih.1, zero_add, zero_sub,
        hcut _ (Or.inr le_rfl), hcut _ (Or.inl le_rfl), Finset.prod_insert hu]
      ring
    · intro j hj k hk
      have hij : idx i + 1 ≤ j := hj i (Finset.mem_insert_self i u)
      have hpow : 2 * (2 : ℤ)^idx i ≤ 2^j := by
        rw [mul_comm, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) hij
      have hpos : (0 : ℤ) < 2^idx i := by positivity
      rw [moment_pair hc, hcut k (by omega), hcut (k + _) (by omega),
        hcut (k - _) (by omega)]
      ring

variable {N : ℕ} [NeZero N]

private lemma split_digit {m i j a b : ℕ} (hi : i < m) (hj : j < m)
    (hij : i + m * a = j + m * b) : i = j ∧ a = b := by
  have he := congrArg (· % m) hij
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  rw [he] at hij
  exact ⟨he, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel hij)⟩

omit [NeZero N] in
lemma rank_succ (v : Site (D+1) N) :
    rank v = (v 0).val + N * rank (fun i : Fin D => v i.succ) := by
  rw [rank, Fin.sum_univ_succ, rank, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]

lemma rank_injective (N D : ℕ) [NeZero N] :
    Function.Injective (rank (N := N) (D := D)) := by
  induction D with
  | zero =>
    intro v w _
    funext i
    exact Fin.elim0 i
  | succ D ih =>
    intro v w h
    rw [rank_succ, rank_succ] at h
    obtain ⟨h₀, ht⟩ := split_digit (v 0).val_lt (w 0).val_lt h
    funext i
    refine Fin.cases (ZMod.val_injective N h₀) (fun j => ?_) i
    exact congrFun (ih ht) j

theorem rank_lt (v : Site D N) : rank v < N^D := by
  induction D with
  | zero => simp [rank]
  | succ D ih =>
    let t := fun i : Fin D => v i.succ
    rw [rank_succ, pow_succ']
    calc
      _ < N + N * rank t := Nat.add_lt_add_right (v 0).val_lt _
      _ = N * (rank t + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left N (ih t)

theorem freq_lt (v : Site D N) (d : Fin D) : freq v d < D*N^D := by
  unfold freq
  calc
    _ < D * rank v + D := Nat.add_lt_add_left d.isLt _
    _ = D * (rank v + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left D (rank_lt v)

theorem freq_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun e : Site D N × Fin D => freq e.1 e.2) := by
  rintro ⟨v, d⟩ ⟨w, e⟩ he
  change freq v d = freq w e at he
  unfold freq at he
  rw [add_comm _ d.val, add_comm _ e.val] at he
  obtain ⟨hd, hv⟩ := split_digit d.isLt e.isLt he
  exact Prod.ext (rank_injective N D hv) (Fin.ext hd)

private def chooseFactor (a : Bool) (x : ℂ) : ℂ := if a then x else 1

private def amplitude (q : ℝ) (a : Bool) : ℂ :=
  if a then (Real.sqrt (1 - q^2) : ℂ) else 0

private def halfWave (q : ℝ) (a : Bool) (i : ℕ) (t : ℝ) : ℂ :=
  chooseFactor a q + amplitude q a * wave i t

private def occupied (q : ℝ) (σ : Config D N) (t : ℝ) : ℂ :=
  ∏ v, chooseFactor (σ v) (channel q v t)

omit [NeZero N] in
private lemma selected_channel (q : ℝ) (a : Bool) (v : Site D N) (t : ℝ) :
    chooseFactor a (channel q v t) =
    ∏ d : Fin D, halfWave q a (freq v d) t * halfWave q a (freq (v - step N d) d) (-t) := by
  cases a <;> simp [chooseFactor, channel, halfWave, amplitude]

-- Reindex each incoming product by torus translation, including its seam.
private lemma collect_bonds (q : ℝ) (σ : Config D N) (t : ℝ) :
    occupied q σ t =
    ∏ e : Site D N × Fin D, halfWave q (σ e.1) (freq e.1 e.2) t *
      halfWave q (σ (e.1 + step N e.2)) (freq e.1 e.2) (-t) := by
  simp_rw [occupied, selected_channel, Fintype.prod_prod_type]
  conv_lhs => rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro d _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  symm
  apply Fintype.prod_equiv (Equiv.addRight (step N d))
  intro x
  simp

private lemma matched {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (a b : Bool) :
    chooseFactor a q * chooseFactor b q + amplitude q a * amplitude q b =
    (bond q a b : ℂ) := by
  have hs : q*q + Real.sqrt (1-q^2) * Real.sqrt (1-q^2) = 1 := by
    rw [Real.mul_self_sqrt (by nlinarith : 0 ≤ 1-q^2)]
    ring
  cases a <;> cases b <;> simp [chooseFactor, amplitude, bond]
  exact_mod_cast hs

private lemma occupied_integral {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (σ : Config D N) :
    (∫ t in (0 : ℝ)..2 * Real.pi, occupied q σ t) =
    (2 * Real.pi : ℂ) * (weight q σ : ℂ) := by
  simp_rw [collect_bonds, halfWave]
  rw [binary_mean _ (freq_injective (D := D) N)
    (fun e => chooseFactor (σ e.1) q) (fun e => amplitude q (σ e.1))
    (fun e => chooseFactor (σ (e.1 + step N e.2)) q)
    (fun e => amplitude q (σ (e.1 + step N e.2))) Finset.univ]
  simp [matched hq hu, Fintype.prod_prod_type, weight]

private def insertion (b : Bool) (v : Site D N) : ℂ :=
  if b ∧ v = 0 then -1 else 1

private def spinFactor (b : Bool) (σ : Config D N) : ℂ :=
  if b then (sign (σ 0) : ℂ) else 1

private lemma insertion_product (b : Bool) (σ : Config D N) :
    (∏ v : Site D N, chooseFactor (σ v) (insertion b v)) = spinFactor b σ := by
  rw [Finset.prod_eq_single_of_mem (0 : Site D N) (Finset.mem_univ _)]
  · cases b <;> cases hs : σ 0 <;> simp [spinFactor, sign, insertion, chooseFactor, hs]
  · intro v _ hv
    simp [chooseFactor, insertion, hv]

private lemma expand_sites (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) (b : Bool) (t : ℝ) :
    (∏ v : Site D N, (1 + insertion b v * z * channel q v t)) =
    ∑ σ : Config D N, spinFactor b σ * mono z σ * occupied q σ t := by
  let F (v : Site D N) (a : Bool) : ℂ :=
    chooseFactor a (insertion b v) * chooseFactor a z * chooseFactor a (channel q v t)
  have H (v : Site D N) : 1 + insertion b v * z * channel q v t = ∑ a, F v a := by
    simp [F, chooseFactor, add_comm]
  simp_rw [H]
  rw [Fintype.prod_sum F]
  apply Finset.sum_congr rfl
  intro σ _
  unfold F
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, insertion_product]
  rfl

private lemma occupied_continuous (q : ℝ) (σ : Config D N) : Continuous (occupied q σ) := by
  unfold occupied chooseFactor channel wave
  apply continuous_finsetProd
  intro v _
  cases hv : σ v <;> simp <;> fun_prop

/-- Inner integrals, with the sign of the occupied site at zero
inserted precisely for the numerator. Both identities hold for every fugacity. -/
theorem inner_eq (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (z : ℂ) (b : Bool) :
    innerAngle D N q z b = (2 * Real.pi : ℂ) * (if b then marked D N q z else phi D N q z) := by
  change (∫ t in (0 : ℝ)..2 * Real.pi, ∏ v : Site D N,
    (1 + insertion b v * z * channel q v t)) = _
  simp_rw [expand_sites]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, occupied_integral hq hu]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, marked, phi, Finset.mul_sum]
    all_goals
      apply Finset.sum_congr rfl
      intro σ _
      simp [spinFactor]
      ring
  · intro σ _
    exact (continuous_const.mul (occupied_continuous q σ)).intervalIntegrable _ _

/-- The common interval length cancels before taking any real part. -/
theorem ratio_eq (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) :
    ratio D N q = mag D N q := by
  funext z
  unfold ratio mag
  rw [inner_eq (D := D) N hq hu, inner_eq (D := D) N hq hu]
  simpa using mul_div_mul_left (marked D N q z) (phi D N q z)
    (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity) : (2 * Real.pi : ℂ) ≠ 0)

end Hypercubic
