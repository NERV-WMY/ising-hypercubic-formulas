import Hypercubic.Base

/-!
A local spin flip for the periodic hypercubic graph. The weight change includes
both bonds in each direction. The marked observable may depend on any finite
set of lifted sites whose projection is injective.
-/

noncomputable section
variable {D : ℕ}

namespace Hypercubic.Locality

open Finset

abbrev Point (D : ℕ) := Fin D → ℤ
abbrev State (D : ℕ) := Point D → Bool
abbrev Test (D : ℕ) := State D → ℂ

def unitStep (d : Fin D) : Point D := fun i => if i = d then 1 else 0

def project (N : ℕ) (x : Point D) : Site D N := fun i => (x i : ZMod N)

def liftState {N : ℕ} (σ : Config D N) : State D := fun x => σ (project N x)

def neighbors (x : Point D) : Finset (Point D) :=
  (univ.image fun d => x + unitStep d) ∪ (univ.image fun d => x - unitStep d)

def Supported (s : Finset (Point D)) (f : Test D) : Prop :=
  ∀ σ τ : State D, (∀ x ∈ s, σ x = τ x) → f σ = f τ

/-- At accuracy modulo `z^n`, keep one unit of slack for the first flip.
With at least two powers still required, this guarantees injectivity. -/
def Fits (N n : ℕ) (s : Finset (Point D)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i, x i - y i + (n : ℤ) ≤ (N : ℤ) + 1

variable {N L n : ℕ} {s t : Finset (Point D)} {x : Point D} {f : Test D}

lemma Fits.mono (hs : Fits N n s) (ht : t ⊆ s) : Fits N n t :=
  fun x hx y hy => hs x (ht hx) y (ht hy)

lemma Fits.inj (hs : Fits N n s) (hn : 2 ≤ n) {a b : Point D}
    (ha : a ∈ s) (hb : b ∈ s) (he : project N a = project N b) : a = b := by
  funext i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) (b i) N).mp (congrFun he i)
  have h₁ := hs a ha b hb i
  have h₂ := hs b hb a ha i
  have : b i - a i = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  exact (sub_eq_zero.mp this).symm

private lemma neighbor_bounds {x y : Point D} (hy : y ∈ neighbors x) (i : Fin D) :
    x i - 1 ≤ y i ∧ y i ≤ x i + 1 := by
  rcases mem_union.mp hy with hp | hm
  · obtain ⟨d, _, rfl⟩ := mem_image.mp hp
    simp only [Pi.add_apply, unitStep]
    split <;> omega
  · obtain ⟨d, _, rfl⟩ := mem_image.mp hm
    simp only [Pi.sub_apply, unitStep]
    split <;> omega

lemma Fits.enlarge (hs : Fits N (n+1) s) (hn : n+1 ≤ N) (hx : x ∈ s) :
    Fits N n (s ∪ neighbors x) := by
  intro a ha b hb i
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · have := hs a ha b hb i
    omega
  · have := hs a ha x hx i
    have := neighbor_bounds hb i
    omega
  · have := hs x hx b hb i
    have := neighbor_bounds ha i
    omega
  · have := neighbor_bounds ha i
    have := neighbor_bounds hb i
    omega

def flipSite {α : Type} [DecidableEq α] (a : α) (σ : α → Bool) : α → Bool :=
  fun b => if b = a then !σ a else σ b

@[simp] lemma flip_same {α : Type} [DecidableEq α] (a : α) (σ : α → Bool) :
    flipSite a σ a = !σ a := by simp [flipSite]

lemma flip_inv {α : Type} [DecidableEq α] (a : α) :
    Function.Involutive (flipSite a) := by
  intro σ
  funext b
  by_cases hb : b = a <;> simp [flipSite, hb]

def factor (q : ℝ) (b : Bool) : ℝ := if b then q⁻¹ else q

def nextTest (q : ℝ) (x : Point D) (f : Test D) : Test D := fun σ =>
  if σ x then 0 else
    ((∏ d : Fin D, factor q (σ (x + unitStep d)) * factor q (σ (x - unitStep d)) : ℝ) : ℂ)
    * f (flipSite x σ)

lemma Supported.next_test (hf : Supported s f) (hx : x ∈ s) (q : ℝ) :
    Supported (s ∪ neighbors x) (nextTest q x f) := by
  intro σ τ he
  have h₀ : ∀ y ∈ s, σ y = τ y := fun y hy => he y (mem_union_left _ hy)
  have h₁ : f (flipSite x σ) = f (flipSite x τ) := by
    apply hf
    intro y hy
    simp only [flipSite, h₀ x hx, h₀ y hy]
  have hp : ∀ d, σ (x + unitStep d) = τ (x + unitStep d) :=
    fun d => he _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ d))))
  have hm : ∀ d, σ (x - unitStep d) = τ (x - unitStep d) :=
    fun d => he _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ d))))
  simp only [nextTest, h₀ x hx, hp, hm, h₁]

lemma Supported.lift_flip (hf : Supported s f) (hx : x ∈ s) (hs : Fits N n s)
    (hn : 2 ≤ n) (σ : Config D N) :
    f (liftState (flipSite (project N x) σ)) = f (flipSite x (liftState σ)) := by
  apply hf
  intro y hy
  have hi : project N y = project N x ↔ y = x :=
    ⟨hs.inj hn hy hx, fun he => congrArg _ he⟩
  simp only [liftState, flipSite, hi]

variable {q : ℝ}

private lemma step_ne (hN : 3 ≤ N) (d : Fin D) : step N d ≠ 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  intro h
  have : (1 : ZMod N) = 0 := by simpa [step] using congrFun h d
  exact one_ne_zero this

private lemma bond_out (hq : 0 < q) (b : Bool) :
    bond q true b = bond q false b * factor q b := by
  cases b <;> simp [bond, factor, hq.ne']

private lemma bond_in (hq : 0 < q) (b : Bool) :
    bond q b true = bond q b false * factor q b := by
  cases b <;> simp [bond, factor, hq.ne']

private lemma flip_bond (hq : 0 < q) (σ : Config D N) (r v w : Site D N)
    (hw : w ≠ 0) (hr : σ r = false) :
    bond q (flipSite r σ v) (flipSite r σ (v + w)) =
      bond q (σ v) (σ (v + w)) *
      (if v = r then factor q (σ (r + w)) else 1) *
      (if v = r - w then factor q (σ (r - w)) else 1) := by
  by_cases h : v = r
  · subst v
    have h₁ : r + w ≠ r := by simpa
    have h₂ : r ≠ r - w := by simpa [eq_sub_iff_add_eq]
    simp [flipSite, h₁, h₂, hr, bond_out hq]
  by_cases hv : v = r - w
  · subst v
    simp [flipSite, h, hr, bond_in hq]
  have h' : v + w ≠ r := fun he => hv (eq_sub_iff_add_eq.mpr he)
  simp [flipSite, h, h', hv]

variable [NeZero N]

lemma flip_weight (hN : 3 ≤ N) (hq : 0 < q) (σ : Config D N) (r : Site D N)
    (hr : σ r = false) :
    weight q (flipSite r σ) = weight q σ *
      ∏ d : Fin D, factor q (σ (r + step N d)) * factor q (σ (r - step N d)) := by
  unfold weight
  rw [prod_comm, prod_comm (s := (univ : Finset (Site D N))) (t := (univ : Finset (Fin D))),
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro d _
  simp_rw [fun v => flip_bond hq σ r v (step N d) (step_ne hN d) hr]
  rw [prod_mul_distrib, prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq', mul_assoc]

lemma flip_mono (σ : Config D N) (r : Site D N) (z : ℂ) (hr : σ r = false) :
    mono z (flipSite r σ) = mono z σ * z := by
  have h : ∀ v, (if flipSite r σ v then z else 1) =
      (if σ v then z else 1) * (if v = r then z else 1) := by
    intro v
    by_cases he : v = r <;> simp [he, hr, flipSite]
  unfold mono
  simp_rw [h]
  rw [prod_mul_distrib, Fintype.prod_ite_eq']

lemma project_add (N : ℕ) (x : Point D) (d : Fin D) :
    project N (x + unitStep d) = project N x + step N d := by
  funext i
  by_cases h : i = d <;> simp [project, unitStep, step, h]

lemma project_sub (N : ℕ) (x : Point D) (d : Fin D) :
    project N (x - unitStep d) = project N x - step N d := by
  funext i
  by_cases h : i = d <;> simp [project, unitStep, step, h]

def expect (N : ℕ) [NeZero N] (q : ℝ) (f : Test D) (z : ℂ) : ℂ :=
  (∑ σ : Config D N, f (liftState σ) * ((weight q σ : ℂ) * mono z σ)) / phi D N q z

/-- One exact power of fugacity is gained. The new support grows at only one site. -/
lemma expect_flip (hN : 3 ≤ N) (hq : 0 < q) (hf : Supported s f)
    (hx : x ∈ s) (hs : Fits N n s) (hn : 2 ≤ n)
    (hf₀ : ∀ σ : State D, σ x = false → f σ = 0) :
    expect N q f = id * expect N q (nextTest q x f) := by
  funext z
  let e := (flip_inv (project N x)).toPerm _
  simp only [Pi.mul_apply, id_eq, expect, ← mul_div_assoc]
  congr 1
  rw [← Equiv.sum_comp e, Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  change f (liftState (flipSite (project N x) σ)) *
      ((weight q (flipSite (project N x) σ) : ℂ) * mono z (flipSite (project N x) σ)) = _
  rw [hf.lift_flip hx hs hn]
  cases hr : σ (project N x) with
  | true =>
      have h : flipSite x (liftState σ) x = false := by simp [liftState, hr]
      rw [hf₀ _ h]
      simp [nextTest, liftState, hr]
  | false =>
      rw [flip_weight hN hq σ _ hr, flip_mono σ _ z hr]
      simp only [nextTest, liftState, hr, Bool.false_eq_true, if_false, project_add,
        project_sub, Complex.ofReal_mul]
      ring

end Hypercubic.Locality
