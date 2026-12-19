import Hypercubic.Disk

/-! Consequences of a zero-free open disk. Roots are indexed with multiplicity. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Finset Complex Polynomial
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N] {q : ℝ}

structure Spectrum (D N : ℕ) [NeZero N] (q : ℝ) where
  n : ℕ
  count : n ≤ N^D
  f : Fin n → ℂ
  small : ∀ i, ‖f i‖ ≤ 1
  factor : ∀ z, phi D N q z = ∏ i, (1 - f i * z)
  geom : ∀ z, ‖z‖ < 1 → (mag D N q z - 1) / 2 =
    (∑ i, f i * z / (1 - f i * z)) / (N:ℂ)^D

lemma spectrum_of_polynomial (P : ℂ[X]) (ev : ∀ z, P.eval z = phi D N q z)
    (hd : P.natDegree ≤ N^D) (hp : phi D N q 0 = 1)
    (hn : ∀ z, ‖z‖ < 1 → phi D N q z ≠ 0)
    (hm : ∀ z, phi D N q z ≠ 0 →
      (mag D N q z - 1) / 2 = -z * (P.derivative.eval z / P.eval z) / (N:ℂ)^D) :
    Nonempty (Spectrum D N q) := by
  classical
  let l := P.roots.toList
  have hf := IsAlgClosed.splits P
  have cnt : l.length ≤ N^D := by simpa [l, ← hf.natDegree_eq_card_roots] using hd
  have hnP : P ≠ 0 := by
    intro e
    simp [← ev, e] at hp
  have hw (i : Fin l.length) : 1 ≤ ‖l.get i‖ := by
    have he : l.get i ∈ P.roots := Multiset.mem_toList.mp (l.get_mem i)
    exact le_of_not_gt (fun h => hn _ h (by rw [← ev]; exact (mem_roots hnP).mp he))
  have h0 (i : Fin l.length) : l.get i ≠ 0 := fun e => by
    have hi := hw i
    rw [e, norm_zero] at hi
    exact one_pos.not_ge hi
  have he : (↑(List.ofFn l.get) : Multiset ℂ) = P.roots := by
    rw [List.ofFn_get]; exact Multiset.coe_toList _
  have prod (z : ℂ) : phi D N q z = P.leadingCoeff * ∏ i, (z - l.get i) := by
    rw [← ev, hf.eval_eq_prod_roots, ← he, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn]
    rfl
  refine ⟨⟨l.length, cnt, fun i => (l.get i)⁻¹, ?_, ?_, ?_⟩⟩
  · intro i
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hw i)
  · intro z
    have e : P.leadingCoeff * (∏ i, (0 - l.get i)) = 1 := (prod 0).symm.trans hp
    rw [prod]
    conv_rhs => rw [← one_mul (∏ i, (1 - (l.get i)⁻¹ * z))]
    conv_rhs => lhs; rw [← e]
    rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    exact (show ∀ a : ℂ, a ≠ 0 → z-a = (0-a)*(1-a⁻¹*z) by
      intro a ha; field_simp; ring) _ (h0 i)
  · intro z hz
    rw [hm z (hn z hz), hf.eval_derivative_div_eval_of_ne_zero (by rw [ev]; exact hn z hz),
      ← he, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [Function.comp_apply]
    have hz' : z ≠ l.get i := fun e => hz.not_ge (e.symm ▸ hw i)
    exact (show ∀ a : ℂ, a ≠ 0 → z ≠ a → -z * (1 / (z-a)) = a⁻¹*z/(1-a⁻¹*z) by
      intro a ha hza
      rw [show 1-a⁻¹*z = -(z-a)/a by field_simp; ring]
      field_simp [sub_ne_zero.mpr hza]
      ) _ (h0 i) hz'

namespace Spectrum
variable (s : Spectrum D N q)

def moments (k : ℕ) : ℝ := (∑ i, (s.f i ^ k).re) / (N:ℝ)^D

lemma moments_le (k : ℕ) : |s.moments k| ≤ 1 := by
  have hc : (s.n:ℝ) ≤ (N:ℝ)^D := by exact_mod_cast s.count
  have hN := NeZero.pos N
  unfold moments
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (N:ℝ)^D), div_le_iff₀ (by positivity), one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin s.n, (1:ℝ) := by
      refine sum_le_sum fun i _ => (abs_re_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (s.small i)
    _ ≤ _ := by simpa using hc

lemma lt {z : ℂ} (hz : ‖z‖ < 1) (i : Fin s.n) : ‖s.f i * z‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (s.small i)) hz

end Spectrum
end Hypercubic
