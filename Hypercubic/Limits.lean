import Hypercubic.Geometry
import Hypercubic.Pressure

/-! Independent normalization checks at zero and large coupling. -/

noncomputable section
variable {D : ℕ}
namespace Hypercubic
open Filter Topology Finset

theorem pressure_zero : pressure D 0 = Real.log 2 := by
  apply tendsto_nhds_unique (pressure_limit (D := D) (K := 0) le_rfl)
  apply (tendsto_const_nhds (x := Real.log 2)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let : NeZero N := ⟨by omega⟩
  rw [periodicPressure, dif_neg (NeZero.ne N)]
  change Real.log 2 = Real.log (spinSum D N 0) / (N:ℝ)^D
  rw [spinSum_zero, Real.log_pow, Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity)]

theorem q_tendsto_zero : Tendsto (fun K : ℝ => Real.exp (-2*K)) atTop (𝓝 0) := by
  have ht : Tendsto (fun K : ℝ => 2*K) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht

theorem cold_spin_limit (N : ℕ) [NeZero N] :
    Tendsto (fun K : ℝ => Real.exp (-(D*K*(N:ℝ)^D)) * spinSum D N K) atTop (𝓝 2) := by
  have hc : Continuous (fun q : ℝ => partition D N q 1) := by
    apply continuous_finsetSum
    intro σ _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro v _
    apply continuous_finsetProd
    intro d _
    unfold bond
    split <;> fun_prop
  have h := (hc.tendsto 0).comp q_tendsto_zero
  rw [cold_partition] at h
  apply h.congr'
  filter_upwards with K
  simp [spinSum_eq, Real.exp_neg]

variable {N : ℕ} [NeZero N]

/-- Keep one spin and every disagreement bit. The allowed bit strings can
be overcounted by all strings for an elementary upper bound. -/
def encode (σ : Config D N) : Bool × (EdgeIndex D N → Bool) :=
  (σ 0, fun e => decide (σ e.1 ≠ σ (e.1 + step N e.2)))

theorem encode_injective (N : ℕ) [NeZero N] : Function.Injective (encode (D := D) (N := N)) := by
  intro σ τ he
  have ho : σ 0 = τ 0 := congrArg Prod.fst he
  let agree (x : Site D N) := (σ x = τ x)
  have hi (v : Site D N) (d : Fin D) : agree (v + step N d) = agree v := by
    have hh := congrFun (congrArg Prod.snd he) (v,d)
    change decide (σ v ≠ σ (v + step N d)) = decide (τ v ≠ τ (v + step N d)) at hh
    unfold agree
    revert hh
    cases σ v <;> cases τ v <;> cases σ (v + step N d) <;> cases τ (v + step N d) <;>
      simp
  funext x
  exact Eq.mp (step_invariant agree hi x).symm ho

theorem partition_bounds (N : ℕ) [NeZero N] {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hu : r ≤ 1) :
    1 ≤ partition D N q r ∧ partition D N q r ≤ 2 * (1+q)^(D*N^D) := by
  let F (b : Bool × (EdgeIndex D N → Bool)) : ℝ := ∏ e, if b.2 e then q else 1
  have hf (b) : 0 ≤ F b := prod_nonneg (fun e _ => by split <;> positivity)
  have eqw (σ : Config D N) : F (encode σ) = weight q σ := by
    simp [F, encode, Fintype.prod_prod_type, weight, bond, ite_not]
  constructor
  · have h := single_le_sum (s := univ)
      (fun σ _ => mul_nonneg (weight_nonneg q hq σ) (pow_nonneg hr (downCount σ)))
      (mem_univ (fun _ : Site D N => false))
    simpa [partition, weight, bond, downCount] using h
  calc
    _ ≤ ∑ σ : Config D N, F (encode σ) := by
      unfold partition
      apply sum_le_sum
      intro σ _
      rw [eqw]
      exact mul_le_of_le_one_right (weight_nonneg q hq σ) (pow_le_one₀ hr hu)
    _ = ∑ b ∈ univ.image (encode (D := D) (N := N)), F b :=
      (sum_image (encode_injective (D := D) N).injOn).symm
    _ ≤ ∑ b, F b := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => hf b)
    _ = 2 * (1+q)^(D*N^D) := by
      have h : (∑ b : EdgeIndex D N → Bool, ∏ e, if b e then q else 1) =
          (1+q)^(D*N^D) := by
        rw [← Fintype.prod_sum (κ := fun _ => Bool)
          (fun (_ : EdgeIndex D N) b => if b then q else 1)]
        simp [EdgeIndex, add_comm, mul_comm]
      rw [Fintype.sum_prod_type]
      simp [F, h, two_mul]

theorem log_partition_bounds (N : ℕ) [NeZero N] {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hu : r ≤ 1) :
    0 ≤ Real.log (partition D N q r) / (N:ℝ)^D ∧
    Real.log (partition D N q r) / (N:ℝ)^D ≤ Real.log 2 / (N:ℝ)^D + D * Real.log (1+q) := by
  obtain ⟨hl,hh⟩ := partition_bounds (D := D) N hq hr hu
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  refine ⟨div_nonneg (Real.log_nonneg hl) (by positivity), ?_⟩
  have he := Real.log_le_log (zero_lt_one.trans_le hl) hh
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at he
  push_cast at he
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

theorem log_two_per_spin [NeZero D] :
    Tendsto (fun N : ℕ => Real.log 2 / (N:ℝ)^D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (NeZero.ne D)).comp tendsto_natCast_atTop_atTop)

theorem pressure_bounds [NeZero D] {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ pressure D K - D*K ∧ pressure D K - D*K ≤ D * Real.log (1 + Real.exp (-2*K)) := by
  have lim := (pressure_limit (D := D) hK).sub_const (D*K)
  have bound : ∀ᶠ N : ℕ in atTop, 0 ≤ periodicPressure D K N - D*K ∧
      periodicPressure D K N - D*K ≤ Real.log 2 / (N:ℝ)^D + D*Real.log (1+Real.exp (-2*K)) := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    let : NeZero N := ⟨by omega⟩
    rw [periodic_eq, add_sub_cancel_left]
    exact log_partition_bounds (D := D) N (Real.exp_pos _).le zero_le_one le_rfl
  refine ⟨ge_of_tendsto lim (bound.mono fun _ h => h.1), ?_⟩
  have ht := (log_two_per_spin (D := D)).add_const (D * Real.log (1 + Real.exp (-2*K)))
  rw [zero_add] at ht
  exact le_of_tendsto_of_tendsto lim ht (bound.mono fun _ h => h.2)

theorem cold_pressure_limit [NeZero D] : Tendsto (fun K : ℝ => pressure D K - D*K) atTop (𝓝 0) := by
  have ht := ((q_tendsto_zero.const_add 1).log (by norm_num)).const_mul (D:ℝ)
  rw [add_zero, Real.log_one, mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_ge_atTop 0).mono fun _ h => (pressure_bounds (D := D) h).1)
    ((eventually_ge_atTop 0).mono fun _ h => (pressure_bounds (D := D) h).2)

end Hypercubic
