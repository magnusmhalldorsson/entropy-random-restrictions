import DropChain
import SpectralInverse
import ColumnCost

/-!
# Proposition 4. From reference tests to local KL bounds

The same per-cell estimates apply to every set of pins. We bound the
worst expected squared discrepancies by the Neumann series, then sum the
chosen output rows before imposing a column bound for the owner block.
-/
noncomputable section
namespace Block.Tests
open EntropyBridge Finset LocalComparison
variable {Ω B A C : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  {ρ π : Ω → ℝ} {v : B → Ω → A} {D : Cells B A C} (t : Tests D v π)

theorem recurrence (h : Supported ρ π) (c : C) :
    worst D v ρ π c ≤ 2 * cellCost D v ρ π c + 2 * ∑ d, t.T c d * worst D v ρ π d := by
  unfold worst
  apply sup'_le
  intro U _
  split
  · next hc =>
      have hh := sum_le_sum (s := D.letters c) fun a _ => gap_step h v (D.free U c hc) a
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
      exact hh.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (t.active_response h U c hc) (by norm_num)))
  · exact add_nonneg (mul_nonneg (by norm_num) (cellCost_nonneg D h v c))
      (mul_nonneg (by norm_num) (sum_nonneg fun d _ =>
        mul_nonneg (t.T_nonneg c d) (worst_nonneg D v ρ π d)))

/-- Non-diagonal contribution (also charged to a cell at i when present). -/
def extra (i : B) (d : C) : ℝ :=
  2 * factor t.s t.K * ∑ c, t.U₀ i c * SpectralInverse.series t.T c d

theorem drop_bound (hs : SpectralInverse.Stable t.T) (h : Supported ρ π)
    {U : Finset B} {i : B} (hi : i ∈ U) :
    residual v ρ π U - residual v ρ π (U.erase i) ≤
      (1+1/t.s)*residual v ρ π {i} + ∑ d, t.extra i d * cellCost D v ρ π d := by
  have hres : (∑ k, t.U₀ i k * worst D v ρ π k) ≤
      2 * ∑ j, (∑ k, t.U₀ i k * SpectralInverse.series t.T k j) * cellCost D v ρ π j := by
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (solve (worst D v ρ π) (cellCost D v ρ π) t.T (SpectralInverse.series t.T)
        (SpectralInverse.series_nonneg t.T t.T_nonneg hs) (SpectralInverse.series_eq t.T hs)
        (t.recurrence h) k) (t.U_nonneg i k)).trans_eq ?_
    simp only [sum_mul, mul_sum, mul_left_comm (t.U₀ i _) 2, mul_assoc]
    rw [sum_comm]
  have hf : 0 ≤ factor t.s t.K := by
    have h₁ := t.s0
    have h₂ : 0 < t.K := lt_of_lt_of_le zero_lt_one t.K1
    unfold factor
    positivity
  refine (scalar_step h v hi t.s0 t.K1 (t.amp U i hi)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left ((t.full_response h hi).trans hres) hf).trans_eq ?_
  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_sum]
  exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm

/-- Column tests for the selected output rows. The first inequality covers
the dummy cell. Each second inequality uses the same column for every row. -/
def Caps (R : Finset B) (W : B → ℝ) : Prop :=
  SpectralInverse.Stable t.T ∧
  (∀ j, (if j ∈ R then 1+1/t.s else 0) ≤ W j) ∧
  ∀ d, (if D.owner d ∈ R then 1+1/t.s else 0) + ∑ i ∈ R, t.extra i d ≤ W (D.owner d)

theorem joint {W : B → ℝ} (hc : t.Caps univ W) (h : Supported ρ π)
    (hρ : ∑ x, ρ x = 1) (hπ : ∑ x, π x = 1)
    (hv : ∀ x y, 0 < π x → 0 < π y → (∀ i, v i x = v i y) → x = y) :
    kl ρ π ≤ ∑ j, W j * residual v ρ π {j} :=
  (drop_chain h v hρ hπ hv _ (fun _ _ hi => t.drop_bound hc.1 h hi)).trans
    (column_cost D h v univ _ t.extra W hc.2.1 hc.2.2)

theorem single {W : B → ℝ} {i : B} (hc : t.Caps {i} W) (h : Supported ρ π) :
    residual v ρ π univ - residual v ρ π (univ.erase i) ≤ ∑ j, W j * residual v ρ π {j} := by
  have hz := column_cost D h v {i} _ t.extra W hc.2.1 hc.2.2
  rw [sum_singleton] at hz
  exact (t.drop_bound hc.1 h (mem_univ i)).trans hz

end Block.Tests
