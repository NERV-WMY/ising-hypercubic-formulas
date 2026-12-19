import Hypercubic.Physical

/-! Identification of the undirected bonds and the two aligned spin maps. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Finset
open scoped Sym2

abbrev EdgeIndex (D N : ℕ) := Site D N × Fin D

def edge (D N : ℕ) (e : EdgeIndex D N) : Sym2 (Site D N) :=
  s(e.1, e.1 + step N e.2)

variable {N : ℕ}

theorem no_loop (hN : 3 ≤ N) (x : Site D N) (d : Fin D) : x + step N d ≠ x := by
  have : Fact (1 < N) := ⟨by omega⟩
  intro he
  have h : step N d = 0 := add_left_cancel (he.trans (add_zero _).symm)
  have h1 : (1 : ZMod N) = 0 := by simpa [step] using congrFun h d
  exact one_ne_zero h1

private lemma distinct_steps (hN : 3 ≤ N) {d e : Fin D} (he : step N d = step N e) :
    d = e := by
  have : Fact (1 < N) := ⟨by omega⟩
  by_contra h
  have h1 : (1 : ZMod N) = 0 := by simpa [step, h] using congrFun he d
  exact one_ne_zero h1

private lemma steps_do_not_cancel (hN : 3 ≤ N) (d e : Fin D) :
    step N d + step N e ≠ 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  intro he
  by_cases h : d = e
  · have h2 : (2 : ZMod N) = 0 := by
      simpa [step, h, one_add_one_eq_two] using congrFun he d
    have hv : (2 : ZMod N).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (show 2 < N by omega)
    rw [h2, ZMod.val_zero] at hv
    omega
  · have h1 : (1 : ZMod N) = 0 := by simpa [step, h] using congrFun he d
    exact one_ne_zero h1

/-- Even at side three, reversing a coordinate bond never gives a second
positive representative. -/
theorem edge_injective (hN : 3 ≤ N) : Function.Injective (edge D N) := by
  rintro ⟨x,d⟩ ⟨y,e⟩ he
  change s(x, x + step N d) = s(y, y + step N e) at he
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,g⟩
  · exact Prod.ext rfl (distinct_steps hN (add_left_cancel h))
  · exfalso
    apply steps_do_not_cancel hN d e
    apply add_left_cancel (a := x)
    rw [← add_assoc, g, ← h, add_zero]

theorem bond_count [NeZero N] (hN : 3 ≤ N) :
    (univ.image (edge D N)).card = D*N^D := by
  rw [card_image_of_injective _ (edge_injective (D := D) hN), card_univ, Fintype.card_prod,
    card_site, Fintype.card_fin, mul_comm]

variable [NeZero N]

/-- A test unchanged by all positive steps is determined by its value at zero. -/
theorem step_invariant {α : Type*} (f : Site D N → α)
    (hf : ∀ v d, f (v + step N d) = f v) (x : Site D N) : f x = f 0 := by
  have walk (v : Site D N) (d : Fin D) (m : ℕ) : f (v + m • step N d) = f v := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ← add_assoc, hf, ih]
  have walk_set (s : Finset (Fin D)) : f (∑ d ∈ s, (x d).val • step N d) = f 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih => rw [sum_insert hd, add_comm, walk, ih]
  have decomp : ∑ d : Fin D, (x d).val • step N d = x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, step]
    simp [nsmul_eq_mul]
  simpa only [decomp] using walk_set univ

def aligned (σ : Config D N) : Prop := ∀ v d, σ v = σ (v + step N d)

theorem two_aligned (σ : Config D N) :
    aligned σ ↔ σ = (fun _ => false) ∨ σ = (fun _ => true) := by
  constructor
  · intro h
    have hm := step_invariant σ (fun v d => (h v d).symm)
    cases h0 : σ 0
    · exact Or.inl (funext fun v => (hm v).trans h0)
    · exact Or.inr (funext fun v => (hm v).trans h0)
  · rintro (rfl | rfl) <;> exact fun _ _ => rfl

theorem aligned_weight (q : ℝ) (σ : Config D N) (h : aligned σ) : weight q σ = 1 := by
  rcases (two_aligned σ).mp h with rfl | rfl <;> simp [weight, bond]

theorem unaligned_weight_zero (σ : Config D N) (h : ¬aligned σ) : weight 0 σ = 0 := by
  unfold aligned at h
  push Not at h
  obtain ⟨v, d, hd⟩ := h
  exact prod_eq_zero (mem_univ v) (prod_eq_zero (mem_univ d) (by simp [bond, hd]))

theorem cold_partition (N : ℕ) [NeZero N] : partition D N 0 1 = 2 := by
  have diff : (fun _ : Site D N => false) ≠ (fun _ => true) := fun e => by
    simpa using congrFun e 0
  have e (σ : Config D N) : weight 0 σ =
      (if σ = (fun _ => false) then 1 else 0) + (if σ = (fun _ => true) then 1 else 0) := by
    by_cases h : aligned σ
    · rw [aligned_weight 0 σ h]
      rcases (two_aligned σ).mp h with rfl | rfl <;> simp [diff, Ne.symm diff]
    · rw [unaligned_weight_zero σ h]
      rw [two_aligned, not_or] at h
      simp [h.1, h.2]
  simp [partition, e, sum_add_distrib, one_add_one_eq_two]

theorem spinSum_zero (N : ℕ) [NeZero N] : spinSum D N 0 = 2^(N^D) := by
  simp [spinSum, Config]

end Hypercubic
