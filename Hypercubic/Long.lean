import Hypercubic.General

/-! Expanded statements in arbitrary dimension. The right sides contain
only the physical parameters, residue arithmetic, elementary functions,
finite products, one-dimensional integrals and the pressure series. -/

noncomputable section
namespace Hypercubic
open Finset Filter Topology

/-- One angular integral and its exact discrete mean. -/
theorem long_partition (D N : ℕ) [NeZero N] (hN : 3 ≤ N) (K H : ℝ) (hK : 0 ≤ K) :
    let q := Real.exp (-2*K)
    let s := Real.sqrt (1-q^2)
    let b := fun (v : Site D N) (a : Fin D) =>
      D * (∑ i : Fin D, N^i.val * (v i).val) + a.val
    let F := fun θ : ℝ => ∏ x : Site D N, ((Real.exp H : ℂ) + (Real.exp (-H) : ℂ) *
      ∏ a : Fin D,
        ((q:ℂ) + (s:ℂ) * Complex.exp (Complex.I * (2:ℂ)^(b x a) * (θ:ℂ))) *
        ((q:ℂ) + (s:ℂ) * Complex.exp (Complex.I * (2:ℂ)^(b (x - step N a) a) * ((-θ:ℝ):ℂ))))
    (fieldSpinSum D N K H : ℂ) = (Real.exp (D*K*(N:ℝ)^D) : ℂ) / (2*Real.pi : ℂ) *
        (∫ θ in (0:ℝ)..2*Real.pi, F θ) ∧
    (fieldSpinSum D N K H : ℂ) = (Real.exp (D*K*(N:ℝ)^D) : ℂ) / (2:ℂ)^(D*N^D) *
        ∑ m ∈ range (2^(D*N^D)), F (2*Real.pi*m/(2:ℝ)^(D*N^D)) :=
  ⟨fieldSpinSum_integral N hN K H hK, fieldSpinSum_eq_grid N hN K H hK⟩

/-- The full angular pressure expression. At H = 0 the damping factor is one.
The inner integrals always stay on a circle strictly inside the activity disk. -/
theorem long_pressure_limit (D : ℕ) (K H : ℝ) (hK : 0 ≤ K) :
    let q := Real.exp (-2*K)
    let s := Real.sqrt (1-q^2)
    let A := fun n : ℕ =>
      let L := n+1
      let b := fun (x : Site D L) (a : Fin D) =>
        D * (∑ i : Fin D, L^i.val * (x i).val) + a.val
      let P := fun (x : Site D L) (θ : ℝ) => ∏ a : Fin D,
        ((q:ℂ) + (s:ℂ) * Complex.exp (Complex.I * (2:ℂ)^(b x a) * (θ:ℂ))) *
        ((q:ℂ) + (s:ℂ) * Complex.exp (Complex.I * (2:ℂ)^(b (x - step L a) a) * ((-θ:ℝ):ℂ)))
      let r := 1 - 1/(2*(n:ℝ))
      let z := fun t : ℝ => (r:ℂ) * Complex.exp (Complex.I * (t:ℂ))
      (∫ t in (0:ℝ)..2*Real.pi,
        (1 + 2 * ∑ k ∈ Ico 1 n,
          (((n:ℝ)-k) * (n+1-(k:ℝ)) / ((n:ℝ)*(n+1))) *
          (Real.exp (-2*|H|)/r)^k * Real.cos (k*t)) *
        ((∫ θ in (0:ℝ)..2*Real.pi, (1-z t * P 0 θ) *
          ∏ x ∈ (univ : Finset (Site D L)).erase 0, (1+z t * P x θ)) /
          (∫ θ in (0:ℝ)..2*Real.pi, ∏ x : Site D L, (1+z t * P x θ))).re) /
        (2*Real.pi)
    Tendsto (fieldPeriodicPressure D K H) atTop
      (𝓝 (D*K + |H| + ∑' j : ℕ,
        3 / (2 * (((j+2:ℕ):ℝ)-1) * (((j+2:ℕ):ℝ)+2)) * (1-A (j+2)))) :=
  field_display_limit H hK

/-- One and the same control on the absolute series for all dimensions,
nonnegative couplings and real fields simultaneously. -/
theorem uniform_all_dimensions :
    TendstoUniformlyOn
      (fun m (a : ℕ × ℝ × ℝ) => ∑ j ∈ range m, |fieldTerm a.1 a.2.1 a.2.2 j|)
      (fun a => ∑' j, |fieldTerm a.1 a.2.1 a.2.2 j|) atTop {a | 0 ≤ a.2.1} := by
  apply tendstoUniformlyOn_tsum_nat
    (f := fun j (a : ℕ × ℝ × ℝ) => |fieldTerm a.1 a.2.1 a.2.2 j|) w_sum
  intro j a ha
  simpa only [Real.norm_eq_abs, abs_abs] using
    fieldTerm_bound (D := a.1) a.2.2 (show 0 ≤ a.2.1 from ha) j

end Hypercubic
