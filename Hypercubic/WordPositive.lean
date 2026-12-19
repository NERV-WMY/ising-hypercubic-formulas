import Hypercubic.WordCore

/-! The zero argument in the inverse-weight polynomial isolates the highest
power of the physical variable. Every step keeps a zero site factor. -/

noncomputable section
namespace Hypercubic.Words
open Finset Polynomial
variable {D N : ℕ}

lemma adjacent_zero (x y : Site D N) :
    (adjacent x y).eval 0 = 0 ∨ (adjacent x y).eval 0 = 1 := by
  rw [adjacent, eval_prod]
  let f := fun a : Fin D => ((if y = x + step N a then X else 1) *
    (if y = x - step N a then X else 1) : Polynomial ℝ).eval 0
  have h (a : Fin D) : f a = 0 ∨ f a = 1 := by
    unfold f
    split_ifs <;> simp
  by_cases hz : ∃ a, f a = 0
  · obtain ⟨a, ha⟩ := hz
    exact Or.inl (prod_eq_zero (mem_univ a) ha)
  · exact Or.inr (prod_eq_one (fun a _ => (h a).resolve_left (fun he => hz ⟨a, he⟩)))

lemma update_le_one (A : Bias D N) (h : ∀ x, (A x).eval 0 ≤ 1) (x y : Site D N) :
    (update A x y).eval 0 ≤ 1 := by
  by_cases he : y = x
  · simp [update, he]
  rw [update, if_neg he, eval_mul]
  rcases adjacent_zero x y with e | e
  · simp [e]
  · rw [e, mul_one, before]
    split
    · exact h y
    · simp

variable [NeZero N]

lemma paths_one_le (k : ℕ) (A : Bias D N) (h : ∀ x, (A x).eval 0 ≤ 1)
    (h0 : ∃ x, (A x).eval 0 ≤ 0) : 1 ≤ (paths k A).eval 0 := by
  induction k generalizing A with
  | zero => simp [paths]
  | succ k ih =>
    obtain ⟨v, hv⟩ := h0
    have hi (x : Site D N) := ih (update A x) (update_le_one A h x)
      ⟨x, by simp [update]⟩
    rw [paths, eval_finsetSum]
    simp only [eval_mul, eval_sub, eval_one]
    refine le_trans ?_ (Finset.single_le_sum (fun x _ =>
      mul_nonneg (sub_nonneg.mpr (h x)) (le_trans zero_le_one (hi x))) (mem_univ v))
    exact one_le_mul_of_one_le_of_one_le (by linarith) (hi v)

theorem paths_mark_pos (k : ℕ) :
    0 < (paths k (mark D N)).eval 0 := by
  refine zero_lt_one.trans_le (paths_one_le k _ ?_ ⟨0, by simp [mark]⟩)
  intro x
  by_cases hx : x = 0 <;> simp [mark, hx]

end Hypercubic.Words
