import Hypercubic.Base

/-! Stability in the open unit polydisk by contracting two half-edges. -/
noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Finset

private lemma merge {a b c x : ℂ} (hx : ‖x‖ < 1)
    (hh : ∀ t : ℂ, ‖t‖ < 1 → a + b*t + c*t^2 ≠ 0) : a + c*x ≠ 0 := by
  by_cases hc : c = 0
  · simpa [hc] using hh 0 (by simp)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*c*a) (show 0 < 2 by decide)
  let r := (-b+w)/(2*c)
  let s := (-b-w)/(2*c)
  have hr : 1 ≤ ‖r‖ := by
    by_contra! h
    apply hh r h
    dsimp [r]
    field_simp
    linear_combination hw
  have hs : 1 ≤ ‖s‖ := by
    by_contra! h
    apply hh s h
    dsimp [s]
    field_simp
    linear_combination hw
  have hprod : r*s = a/c := by
    dsimp [r,s]
    field_simp
    linear_combination -hw
  intro h
  have he : x = -(r*s) := by
    rw [hprod, ← neg_div]
    apply (eq_div_iff hc).2
    linear_combination h
  rw [he, norm_neg, norm_mul] at hx
  exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le hr hs)) hx

private lemma edge_stable {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (1 + q*a) + (q+a)*b ≠ 0 := by
  have hqa : ‖(q:ℂ)*a‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg a) hu) ha
  have hn : 1 + (q:ℂ)*a ≠ 0 := by
    intro h
    have : (q:ℂ)*a = -1 := by linear_combination h
    simp [this] at hqa
  have le : ‖(q:ℂ)+a‖ ≤ ‖1+(q:ℂ)*a‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h : 0 ≤ (1 - q^2) * (1 - ‖a‖^2) :=
      mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg a])
    rw [Complex.sq_norm] at h
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply] at h ⊢
    nlinarith
  intro h
  have e : ((q:ℂ)+a)*b = -(1+q*a) := by linear_combination h
  have lt : ‖(q:ℂ)+a‖ * ‖b‖ < ‖1+q*a‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (norm_nonneg b))
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) hb)
  rw [← norm_mul, e, norm_neg] at lt
  exact (lt_irrefl _ lt)

private lemma join_edge {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    (a b c d : ℂ) (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      a + b*x + c*y + d*x*y ≠ 0)
    (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    a + q*b*x + q*c*y + d*x*y ≠ 0 := by
  have h₁ (t : ℂ) (ht : ‖t‖ < 1) :
      (a+c*t)*(1+q*t) + (b+d*t)*(q+t)*x ≠ 0 := by
    apply merge (b := (a+c*t)*(q+t)+(b+d*t)*(1+q*t)) hx
    intro s hs
    convert mul_ne_zero (h s t hs ht) (edge_stable hq hu ht hs) using 1
    ring
  convert merge (a := a + q*b*x) (b := a*q+c+(b+d*q)*x)
    (c := c*q + d*x) hy (fun t ht => ?_) using 1
  · ring
  convert h₁ t ht using 1
  ring

private def activity {ι : Type} [Fintype ι] (z : ι → ℂ) (σ : ι → Bool) : ℂ :=
  ∏ v, if σ v then z v else 1

private def stable {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ v, ‖z v‖ < 1) → (∑ σ, f σ * activity z σ) ≠ 0

private lemma stable_one {ι : Type} [Fintype ι] [DecidableEq ι] : stable (ι := ι) (fun _ => 1) := by
  classical
  intro z hz
  simp only [one_mul, activity]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun v s => if s then z v else 1)]
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  intro h
  have he : z v = -1 := by linear_combination h
  simpa [he] using hz v

private lemma stable_step {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℂ}
    (hf : stable f) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (a b : ι) :
    stable (fun σ => (bond q (σ a) (σ b) : ℂ) * f σ) := by
  classical
  by_cases eq : a = b
  · simpa [eq, bond] using hf
  intro z hz
  let g (σ : ι → Bool) := f σ *
    ∏ v ∈ (univ.erase a).erase b, if σ v then z v else 1
  let term (r s : Bool) := ∑ σ : ι → Bool,
    if σ a = r ∧ σ b = s then g σ else 0
  have split (w : ι → ℂ) (e : ∀ v, v ≠ a → v ≠ b → w v = z v) (u : ℝ) :
      (∑ σ : ι → Bool, (bond u (σ a) (σ b) : ℂ) * f σ * activity w σ) =
      term false false + u * term true false * w a + u * term false true * w b +
        term true true * w a * w b := by
    dsimp only [term]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro σ _
    have hprod :
        activity w σ = (if σ a then w a else 1) * ((if σ b then w b else 1) *
          ∏ v ∈ (univ.erase a).erase b, if σ v then z v else 1) := by
      unfold activity
      rw [← Finset.mul_prod_erase _ _ (mem_univ a),
        ← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm eq, mem_univ b⟩)]
      congr 2
      refine Finset.prod_congr rfl ?_
      intro v hv
      rw [e v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1]
    rw [hprod]
    cases ha : σ a <;> cases hb : σ b <;> simp [g, bond] <;> ring
  rw [split z (fun _ _ _ => rfl) q]
  apply join_edge hq hu _ _ _ _ _ _ _ (hz a) (hz b)
  intro x y hx hy
  let w (v : ι) := if v = a then x else if v = b then y else z v
  have hn := hf w (by
    intro v
    unfold w
    split_ifs
    · exact hx
    · exact hy
    · exact hz v)
  have e := split w (by intro v h k; simp [w, h, k]) 1
  have ha : w a = x := by simp [w]
  have hb : w b = y := by simp [w, Ne.symm eq]
  simp only [show ∀ r s, bond 1 r s = 1 by intros; simp [bond], Complex.ofReal_one,
    one_mul, ha, hb] at e
  rwa [← e]

theorem phi_ne (N : ℕ) [NeZero N] {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) : phi D N q z ≠ 0 := by
  classical
  let E (e : Site D N × Fin D) (σ : Config D N) :=
    (bond q (σ e.1) (σ (e.1 + step N e.2)) : ℂ)
  have h (s : Finset (Site D N × Fin D)) : stable (fun σ => ∏ e ∈ s, E e σ) := by
    induction s using Finset.induction_on with
    | empty => simpa using (stable_one (ι := Site D N))
    | @insert e s he ih =>
      simp only [Finset.prod_insert he]
      exact stable_step ih hq hu e.1 (e.1 + step N e.2)
  simpa only [phi, weight, mono, Complex.ofReal_prod, Fintype.prod_prod_type,
    E, activity] using h univ (fun _ => z) (fun _ => hz)

end Hypercubic
