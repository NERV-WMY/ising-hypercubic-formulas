import Mathlib

/-! Data of the hypercubic torus and the pressure display. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic

abbrev Site (D N : ℕ) := Fin D → ZMod N
abbrev Config (D N : ℕ) := Site D N → Bool

variable {N : ℕ} [NeZero N]

def step (N : ℕ) (d : Fin D) : Site D N := fun i => if i = d then 1 else 0

def bond (q : ℝ) (a b : Bool) : ℝ := if a = b then 1 else q

def weight (q : ℝ) (σ : Config D N) : ℝ :=
  ∏ v : Site D N, ∏ d : Fin D, bond q (σ v) (σ (v + step N d))

def sign (a : Bool) : ℝ := if a then -1 else 1

def mono (z : ℂ) (σ : Config D N) : ℂ := ∏ v : Site D N, if σ v then z else 1

def phi (D N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) : ℂ :=
  ∑ σ : Config D N, (weight q σ : ℂ) * mono z σ

def marked (D N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) : ℂ :=
  ∑ σ : Config D N, (sign (σ 0) : ℂ) * ((weight q σ : ℂ) * mono z σ)

def mag (D N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) : ℂ :=
  marked D N q z / phi D N q z

def rank (v : Site D N) : ℕ := ∑ i : Fin D, N^i.val * (v i).val

def freq (v : Site D N) (d : Fin D) : ℕ := D * rank v + d.val

def wave (j : ℕ) (t : ℝ) : ℂ := Complex.exp (Complex.I * (2:ℂ)^j * (t:ℂ))

def channel (q : ℝ) (v : Site D N) (t : ℝ) : ℂ :=
  ∏ d : Fin D,
    ((q:ℂ) + (Real.sqrt (1-q^2) : ℂ) * wave (freq v d) t) *
    ((q:ℂ) + (Real.sqrt (1-q^2) : ℂ) * wave (freq (v - step N d) d) (-t))

def innerAngle (D N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) (b : Bool) : ℂ :=
  ∫ t in (0:ℝ)..2*Real.pi, ∏ v : Site D N,
    (1 + (if b ∧ v = 0 then (-1:ℂ) else 1) * z * channel q v t)

def ratio (D N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) : ℂ :=
  innerAngle D N q z true / innerAngle D N q z false

def radius (n : ℕ) : ℝ := 1 - 1/(2*(n:ℝ))

def h (n k : ℕ) : ℝ :=
  ((n:ℝ) - k) * (n + 1 - (k:ℝ)) / ((n:ℝ) * (n + 1))

def kernel (n : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Ico 1 n, h n k * (radius n ^ k)⁻¹ * Real.cos (k*t)

def outer (n : ℕ) (M : ℂ → ℂ) : ℝ :=
  (∫ t in (0:ℝ)..2*Real.pi, kernel n t *
    (M ((radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ)))).re) / (2*Real.pi)

def B (n : ℕ) (μ : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Ico 1 n, h n k * μ k

def Expansion (M : ℂ → ℂ) (μ : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 →
    HasSum (fun k : ℕ => (μ (k+1) : ℂ) * z^(k+1)) ((M z - 1) / 2)

end Hypercubic
