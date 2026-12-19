import Hypercubic.Pressure

/-!
Free hypercubes are indexed by the same tuples of residues as the periodic hypercubes.
In each positive direction, the bond from coordinate N - 1 to zero is deleted.
-/

noncomputable section
namespace Hypercubic
variable {D : ℕ}
open Filter Topology Finset

/-- The physical spin sum with all families of wrapping bonds removed. -/
def freeSpinSum (D N : ℕ) [NeZero N] (K : ℝ) : ℝ :=
  ∑ σ : Config D N, Real.exp (K * ∑ v : Site D N, ∑ d : Fin D,
    if (v d).val + 1 = N then 0 else sign (σ v) * sign (σ (v + step N d)))

def freePressure (D : ℕ) (K : ℝ) (N : ℕ) : ℝ :=
  if h : N = 0 then 0 else
    have : NeZero N := ⟨h⟩
    Real.log (freeSpinSum D N K) / (N : ℝ)^D

private lemma wrap_iff {N : ℕ} [NeZero N] (x : ZMod N) : x.val + 1 = N ↔ x = -1 := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change x.val.succ = n.succ ↔ x = -1
    rw [Nat.succ.injEq, ← (ZMod.val_injective _).eq_iff, ZMod.val_neg_one]

/-- The deleted set has exactly one face of N^(D−1) bonds per direction. -/
theorem wrapping_count (N : ℕ) [NeZero N] :
    (∑ v : Site D N, ∑ d : Fin D, if (v d).val + 1 = N then (1:ℝ) else 0) =
      D * (N:ℝ)^(D-1) := by
  have face (d : Fin D) :
      (∑ v : Site D N, if v d = -1 then (1:ℝ) else 0) = (N:ℝ)^(D-1) := by
    let e := Equiv.funSplitAt d (ZMod N)
    have hsum := e.sum_comp (fun p => if p.1 = -1 then (1:ℝ) else 0)
    change (∑ v : Site D N, if v d = -1 then (1:ℝ) else 0) = _ at hsum
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    simp [ZMod.card, Fintype.card_subtype_compl]
  rw [Finset.sum_comm]
  simp only [wrap_iff, face, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma deleted_energy {N : ℕ} [NeZero N] {K : ℝ} (hK : 0 ≤ K) (σ : Config D N) :
    |K * (∑ v : Site D N, ∑ d : Fin D, if (v d).val + 1 = N then 0 else
          sign (σ v) * sign (σ (v + step N d))) -
     K * (∑ v : Site D N, ∑ d : Fin D, sign (σ v) * sign (σ (v + step N d)))| ≤
      K * (D * (N:ℝ)^(D-1)) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hK, ← wrapping_count N, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hK
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  by_cases hw : (v d).val + 1 = N
  · cases σ v <;> cases σ (v + step N d) <;> norm_num [hw, sign]
  · simp [hw]

private lemma log_sum_exp_le {α : Type} [Fintype α] [Nonempty α] (f g : α → ℝ)
    (C : ℝ) (hle : ∀ x, f x ≤ g x + C) :
    Real.log (∑ x, Real.exp (f x)) ≤ Real.log (∑ x, Real.exp (g x)) + C := by
  have hpos (w : α → ℝ) : 0 < ∑ x, Real.exp (w x) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [← Real.log_exp C, ← Real.log_mul (hpos g).ne' (Real.exp_pos _).ne']
  apply Real.log_le_log (hpos f)
  rw [Finset.sum_mul]
  exact sum_le_sum fun x _ => by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hle x)

private lemma log_sum_exp_bound {α : Type} [Fintype α] [Nonempty α] (f g : α → ℝ)
    (C : ℝ) (hb : ∀ x, |f x - g x| ≤ C) :
    |Real.log (∑ x, Real.exp (f x)) - Real.log (∑ x, Real.exp (g x))| ≤ C := by
  have fg := log_sum_exp_le f g C (fun x => by linarith [(abs_le.mp (hb x)).2])
  have gf := log_sum_exp_le g f C (fun x => by linarith [(abs_le.mp (hb x)).1])
  rw [abs_le]
  constructor <;> linarith

/-- Removing exactly the periodic seams changes the logarithm per spin
by at most the coupling times the number of deleted bonds per spin. -/
theorem free_periodic_bound [NeZero D] {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |freePressure D K N - periodicPressure D K N| ≤ D * K / N := by
  let : NeZero N := ⟨by omega⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [freePressure, periodicPressure, dif_neg (NeZero.ne N), dif_neg (NeZero.ne N)]
  change |Real.log (freeSpinSum D N K) / (N:ℝ)^D -
    Real.log (spinSum D N K) / (N:ℝ)^D| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hn D)]
  calc
    _ ≤ (K * (D * (N:ℝ)^(D-1))) / (N:ℝ)^D := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold freeSpinSum spinSum
      exact log_sum_exp_bound _ _ _ (deleted_energy hK)
    _ = _ := by
      have hDn : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
      have : (N:ℝ)^D = (N:ℝ)^(D-1)*N := by rw [← pow_succ, Nat.sub_add_cancel hDn]
      rw [this]
      field_simp

/-- The free hypercube converges to the same evaluated series as the torus. -/
theorem free_limit [NeZero D] (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (freePressure D K) atTop (𝓝 (pressure D K)) := by
  have hb := tendsto_const_div_atTop_nhds_zero_nat (D*K)
  have ht := pressure_limit (D := D) hK
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf := half_pos hε
  filter_upwards [eventually_ge_atTop 3, hb.eventually (gt_mem_nhds hhalf),
    (Metric.tendsto_nhds.mp ht) _ hhalf] with N hN hsmall htorus
  exact (dist_triangle _ (periodicPressure D K N) _).trans_lt
    (by
      have hdiff : dist (freePressure D K N) (periodicPressure D K N) < ε / 2 := by
        rw [Real.dist_eq]
        exact (free_periodic_bound hK hN).trans_lt hsmall
      linarith)

end Hypercubic
