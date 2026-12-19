import Hypercubic.Endpoint
import Hypercubic.Local
import Hypercubic.FieldFilter

/-!
The physical fugacity damps the Fourier coefficients. The auxiliary integration
circle is fixed by the index, independently of the physical field.
-/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Filter Topology Finset

def fieldActivity (H : ℝ) : ℝ := Real.exp (-2*|H|)

def fieldCoefficient (D : ℕ) (K H : ℝ) (n : ℕ) : ℝ :=
  fieldOuter n (fieldActivity H) (ratio D (n+1) (Real.exp (-2*K)))

/-- Index j starts at zero. The displayed index is n = j + 2. -/
def fieldTerm (D : ℕ) (K H : ℝ) (j : ℕ) : ℝ :=
  w (j+2) * (1 - fieldCoefficient D K H (j+2))

def fieldPressure (D : ℕ) (K H : ℝ) : ℝ := D*K + |H| + ∑' j, fieldTerm D K H j

def fieldApprox (D : ℕ) (K H : ℝ) (M : ℕ) : ℝ :=
  D*K + |H| + ∑ j ∈ range (M-1), fieldTerm D K H j

lemma fieldActivity_pos (H : ℝ) : 0 < fieldActivity H := Real.exp_pos _

lemma fieldActivity_le (H : ℝ) : fieldActivity H ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg H))

lemma coupling_le_one {K : ℝ} (hK : 0 ≤ K) : Real.exp (-2*K) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

/-- The radial logarithm formula includes the endpoint of the closed interval.
The endpoint argument uses summable domination, independently of the interior
power series for the logarithm. -/
theorem field_log_series {N : ℕ} [NeZero N] {q : ℝ} (s : Spectrum D N q)
    (hq : 0 < q) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    HasSum (fun j : ℕ => w (j+2) * (1 - B (j+2) (fun k => s.moments k * r^k)))
      (Real.log (partition D N q r) / (N:ℝ)^D) := by
  rcases hr'.eq_or_lt with e | hl
  · subst r
    simpa only [one_pow, mul_one] using endpoint s hq
  · have h := cesaro (s.logarithm r hr hl) (damped_bound s hq hr hl.le)
    rw [phi_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (partition_pos (D := D) N q hq.le r hr)] at h
    exact h

variable {K : ℝ}

theorem fieldCoefficient_eq (H : ℝ) (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n)
    (s : Spectrum D (n+1) (Real.exp (-2*K))) :
    fieldCoefficient D K H n = B n (fun k => s.moments k * fieldActivity H ^ k) := by
  rw [fieldCoefficient, ratio_eq (D := D) (n+1) (Real.exp_pos _) (coupling_le_one hK)]
  exact fieldOuter_eq s.expansion s.moments_le hn _

theorem fieldCoefficient_bound (H : ℝ) (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    fieldCoefficient D K H n ∈ Set.Icc (0:ℝ) 2 := by
  obtain ⟨s⟩ := has_spectrum (D := D) (n+1) (Real.exp_pos _) (coupling_le_one hK)
  rw [fieldCoefficient_eq H hK hn s, Set.mem_Icc]
  have bd := damped_bound s (Real.exp_pos _) (fieldActivity_pos H).le (fieldActivity_le H) n hn
  rw [abs_le] at bd
  constructor <;> linarith

theorem fieldTerm_bound (H : ℝ) (hK : 0 ≤ K) (j : ℕ) :
    ‖fieldTerm D K H j‖ ≤ w (j+2) := by
  have h := fieldCoefficient_bound (D := D) H hK (n := j+2) (by omega)
  rw [Set.mem_Icc] at h
  apply dominated_term
  rw [abs_le]
  constructor <;> linarith

theorem fieldSummable (H : ℝ) (hK : 0 ≤ K) : Summable (fieldTerm D K H) :=
  w_sum.of_norm_bounded (fieldTerm_bound (D := D) H hK)

private theorem fieldRemainder {f : ℕ → ℝ} {x : ℝ} (hs : HasSum f x)
    (hb : ∀ j, ‖f j‖ ≤ w (j+2)) (m : ℕ) :
    |x - ∑ j ∈ range m, f j| ≤ tail (m+1) := by
  have hh : Summable (fun i => f (i+m)) := (summable_nat_add_iff m).mpr hs.summable
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m, add_sub_cancel_left,
    ← Real.norm_eq_abs, ← (w_tail m).tsum_eq]
  exact (norm_tsum_le_tsum_norm hh.norm).trans
    (hh.norm.tsum_le_tsum (fun i => hb (i+m)) (w_tail m).summable)

theorem field_truncation (H : ℝ) (hK : 0 ≤ K) {M : ℕ} (hM : 1 ≤ M) :
    |fieldPressure D K H - fieldApprox D K H M| ≤ tail M := by
  rw [fieldPressure, fieldApprox, add_sub_add_left_eq_sub]
  simpa only [Nat.sub_add_cancel hM] using
    fieldRemainder (fieldSummable (D := D) H hK).hasSum (fieldTerm_bound (D := D) H hK) (M-1)

/-- The first n-1 moments are identical on every hypercube of side at least n
with side at least three. Multiplying by the field weights preserves this. -/
theorem field_stabilized {N : ℕ} [NeZero N] (hN : 3 ≤ N) (H : ℝ) (hK : 0 ≤ K)
    (s : Spectrum D N (Real.exp (-2*K))) {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    fieldCoefficient D K H n = B n (fun k => s.moments k * fieldActivity H ^ k) := by
  obtain ⟨v⟩ := has_spectrum (D := D) (n+1) (Real.exp_pos _) (coupling_le_one hK)
  rw [fieldCoefficient_eq H hK hn v]
  unfold B
  congr 2
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
  dsimp only
  rw [local_moments (by omega : 3 ≤ n+1) hN (Real.exp_pos _) (coupling_le_one hK)
    v.expansion s.expansion (by omega : 0 < k) (by omega) (by omega)]

theorem field_log_truncation (H : ℝ) (hK : 0 ≤ K) {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    |D*K + |H| + Real.log (partition D N (Real.exp (-2*K)) (fieldActivity H)) / (N:ℝ)^D -
      fieldApprox D K H N| ≤ tail N := by
  obtain ⟨s⟩ := has_spectrum (D := D) N (Real.exp_pos _) (coupling_le_one hK)
  rw [fieldApprox, add_sub_add_left_eq_sub]
  have e : (∑ j ∈ range (N-1), fieldTerm D K H j) =
      ∑ j ∈ range (N-1), w (j+2) * (1 - B (j+2) (fun k => s.moments k * fieldActivity H ^ k)) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [fieldTerm, field_stabilized hN H hK s (by omega) (by omega)]
  rw [e]
  have hb (j : ℕ) := dominated_term j
    (damped_bound s (Real.exp_pos _) (fieldActivity_pos H).le (fieldActivity_le H) (j+2) (by omega))
  simpa only [Nat.sub_add_cancel (show 1 ≤ N by omega)] using
    fieldRemainder (field_log_series s (Real.exp_pos _) (fieldActivity_pos H).le
      (fieldActivity_le H)) hb (N-1)

/-- Uniform absolute convergence jointly on all couplings and fields in scope. -/
theorem field_uniform_absolute :
    TendstoUniformlyOn (fun m (p : ℝ × ℝ) => ∑ j ∈ range m, |fieldTerm D p.1 p.2 j|)
      (fun p => ∑' j, |fieldTerm D p.1 p.2 j|) atTop {p | 0 ≤ p.1} := by
  apply tendstoUniformlyOn_tsum_nat (f := fun j (p : ℝ × ℝ) => |fieldTerm D p.1 p.2 j|) w_sum
  intro j p hp
  simpa only [Real.norm_eq_abs, abs_abs] using fieldTerm_bound (D := D) p.2 (show 0 ≤ p.1 from hp) j

theorem field_uniform_series :
    TendstoUniformlyOn (fun M (p : ℝ × ℝ) => fieldApprox D p.1 p.2 M)
      (fun p => fieldPressure D p.1 p.2) atTop {p | 0 ≤ p.1} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, tendsto_tail.eventually (gt_mem_nhds hε)] with M hM ht
  intro p hp
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (field_truncation (D := D) p.2 (show 0 ≤ p.1 from hp) hM) ht

end Hypercubic
