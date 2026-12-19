import Hypercubic.Angle
import Hypercubic.LocalSpin

/-! Site factors as polynomials in the inverse squared disagreement weight.
The finite transition selects one site and preserves factors at earlier sites.
The origin mark is -1, all other initial factors are one. -/

noncomputable section
namespace Hypercubic.Words
open Finset Polynomial Locality
variable {D N : ℕ}

abbrev Bias (D N : ℕ) := Site D N → Polynomial ℝ

def mark (D N : ℕ) : Bias D N := fun x => if x = 0 then -1 else 1

def before (A : Bias D N) (x y : Site D N) : Polynomial ℝ :=
  if Hypercubic.rank y < Hypercubic.rank x then A y else 1

def adjacent (x y : Site D N) : Polynomial ℝ :=
  ∏ a : Fin D, (if y = x + step N a then X else 1) *
    (if y = x - step N a then X else 1)

def update (A : Bias D N) (x y : Site D N) : Polynomial ℝ :=
  if y = x then 0 else before A x y * adjacent x y

variable [NeZero N]

/-- The transition formula is a finite polynomial recursion. -/
def paths : ℕ → Bias D N → Polynomial ℝ
  | 0, _ => 1
  | k+1, A => ∑ x : Site D N, (1 - A x) * paths k (update A x)

/-- Evaluation of a site product at the inverse squared bond factor t. -/
def test (A : Bias D N) (t : ℝ) (σ : Config D N) : ℝ :=
  ∏ y : Site D N, if σ y then (A y).eval t else 1

lemma test_mark (t : ℝ) (σ : Config D N) :
    test (mark D N) t σ = sign (σ 0) := by
  rw [test, ← Finset.mul_prod_erase _ _ (mem_univ (0 : Site D N))]
  have h : (∏ y ∈ (univ : Finset (Site D N)).erase 0,
      if σ y then (mark D N y).eval t else 1) = 1 :=
    prod_eq_one (fun y hy => by simp [mark, (mem_erase.mp hy).1])
  rw [h]
  simp [mark, sign]

lemma test_before (A : Bias D N) (x : Site D N) (t : ℝ) (σ : Config D N) :
    test (before A x) t σ = ∏ y ∈ univ.filter (fun y : Site D N =>
      Hypercubic.rank y < Hypercubic.rank x), if σ y then (A y).eval t else 1 := by
  rw [test, prod_filter]
  refine prod_congr rfl fun y _ => ?_
  by_cases hy : Hypercubic.rank y < Hypercubic.rank x <;> simp [before, hy]

/-- Split by the last selected site in the base-N ordering. -/
lemma telescope (A : Bias D N) (t : ℝ) (σ : Config D N) :
    test A t σ = 1 - ∑ x, (1 - (A x).eval t) *
      (if σ x then test (before A x) t σ else 0) := by
  let : LinearOrder (Site D N) := LinearOrder.lift' Hypercubic.rank (rank_injective N D)
  let f := fun x => if σ x then (A x).eval t else (1:ℝ)
  have hs := prod_one_sub_ordered (univ : Finset (Site D N)) (fun x => 1 - f x)
  simp only [sub_sub_cancel] at hs
  refine hs.trans ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [test_before]
  cases hx : σ x <;> simp only [f, hx, Bool.false_eq_true, if_false, if_true,
    sub_self, zero_mul, mul_zero]
  rfl

lemma test_flip_before (A : Bias D N) (x : Site D N) (t : ℝ) (σ : Config D N) :
    test (before A x) t (flipSite x σ) = test (before A x) t σ := by
  rw [test_before, test_before]
  refine prod_congr rfl fun y hy => ?_
  have h : y ≠ x := fun e => (lt_irrefl _) (e ▸ (mem_filter.mp hy).2)
  simp [flipSite, h]

lemma test_adjacent (x : Site D N) (t : ℝ) (σ : Config D N) :
    test (adjacent x) t σ =
      ∏ a : Fin D, (if σ (x + step N a) then t else 1) *
                    (if σ (x - step N a) then t else 1) := by
  let f (v y : Site D N) := if y = v then (if σ v then t else 1) else 1
  have h (y : Site D N) :
      (if σ y then (adjacent x y).eval t else 1) =
        ∏ a : Fin D, f (x + step N a) y * f (x - step N a) y := by
    have hf (v : Site D N) :
        f v y = if σ y then (if y = v then (t:ℝ) else 1) else 1 := by
      by_cases e : y = v <;> simp [f, e]
    simp_rw [hf]
    cases hy : σ y
    · simp
    · simp only [if_true, adjacent, eval_prod, eval_mul]
      refine prod_congr rfl fun a _ => ?_
      split_ifs <;> simp
  unfold test
  simp_rw [h]
  rw [prod_comm]
  refine prod_congr rfl fun d _ => ?_
  rw [prod_mul_distrib]
  simp only [f, Fintype.prod_ite_eq']

lemma test_update (A : Bias D N) (x : Site D N) (t : ℝ) (σ : Config D N) (hx : σ x = false) :
    test (update A x) t σ = test (before A x) t σ * test (adjacent x) t σ := by
  unfold test
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun y _ => ?_
  by_cases e : y = x
  · simp [e, hx]
  · cases σ y <;> simp [update, e]

lemma test_update_zero (A : Bias D N) (x : Site D N) (t : ℝ) (σ : Config D N)
    (hx : σ x = true) : test (update A x) t σ = 0 := by
  exact prod_eq_zero (mem_univ x) (by simp [hx, update])

lemma factor_pair (q : ℝ) (hq : 0 < q) (b c : Bool) :
    factor q b * factor q c = q^2 *
      ((if b then (q^2)⁻¹ else 1) * (if c then (q^2)⁻¹ else 1)) := by
  cases b <;> cases c <;> simp only [Locality.factor, Bool.false_eq_true, if_false, if_true] <;> field_simp

lemma flip_identity (hN : 3 ≤ N) {q : ℝ} (hq : 0 < q) (A : Bias D N)
    (x : Site D N) (σ : Config D N) (hx : σ x = false) :
    test (before A x) (q^2)⁻¹ (flipSite x σ) * weight q (flipSite x σ) =
      (q^2)^D * (test (update A x) (q^2)⁻¹ σ * weight q σ) := by
  rw [flip_weight hN hq _ _ hx, test_flip_before, test_update _ _ _ _ hx, test_adjacent]
  simp_rw [factor_pair q hq]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

end Hypercubic.Words
