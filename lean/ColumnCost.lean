import Groups
import CellCost

/-!
# Aggregating cell costs by block

A symbol belongs to at most one cell of its block. The base inequality
pays for symbols outside those cells. Neither coverage nor positivity of
the individual matrix entries is needed in this step.
-/
noncomputable section
namespace Block
open EntropyBridge Finset

variable {Ω B A C : Type*} [Fintype Ω] [Fintype B] [DecidableEq B] [DecidableEq A]
  {ρ π : Ω → ℝ}

def cellCost (D : Cells B A C) (v : B → Ω → A) (ρ π : Ω → ℝ) (d : C) :=
  ∑ a ∈ D.letters d, expense v ρ π (D.owner d) a

theorem cellCost_nonneg (D : Cells B A C) (h : Supported ρ π) (v : B → Ω → A)
    (d : C) : 0 ≤ cellCost D v ρ π d :=
  sum_nonneg fun a _ => expense_nonneg h v _ a

variable [Fintype A] [Fintype C]

theorem cellCost_sum_le (D : Cells B A C) (h : Supported ρ π) (v : B → Ω → A)
    (j : B) : (∑ d with D.owner d = j, cellCost D v ρ π d) ≤ residual v ρ π {j} := by
  let s := univ.filter fun d => D.owner d = j
  have owner : ∀ d ∈ s, D.owner d = j := fun d hd => (mem_filter.mp hd).2
  have hd : (s : Set C).PairwiseDisjoint D.letters := by
    intro c hc d he hne
    exact disjoint_left.mpr fun a ha hb =>
      hne (D.unique c d ((owner c hc).trans (owner d he).symm) a ha hb)
  calc
    _ = ∑ a ∈ s.biUnion D.letters, expense v ρ π j a := by
      rw [sum_biUnion hd]
      refine sum_congr rfl fun d he => ?_
      simp only [cellCost, owner d he]
    _ ≤ ∑ a, expense v ρ π j a := sum_le_univ_sum_of_nonneg (expense_nonneg h v j)
    _ = _ := expense_sum h v j

theorem column_cost (D : Cells B A C) (h : Supported ρ π) (v : B → Ω → A)
    (R : Finset B) (k : ℝ) (P : B → C → ℝ) (W : B → ℝ)
    (base : ∀ j, (if j ∈ R then k else 0) ≤ W j)
    (dom : ∀ d, (if D.owner d ∈ R then k else 0) + ∑ i ∈ R, P i d ≤ W (D.owner d)) :
    (∑ i ∈ R, (k * residual v ρ π {i} + ∑ d, P i d * cellCost D v ρ π d)) ≤
      ∑ j, W j * residual v ρ π {j} := by
  let r := fun j => if j ∈ R then k else 0
  let q := fun j => W j - r j
  have hq : ∀ j, 0 ≤ q j := fun j => sub_nonneg.mpr (base j)
  have hbase : (∑ i ∈ R, k * residual v ρ π {i}) = ∑ j, r j * residual v ρ π {j} := by
    simp [r, ite_mul]
  have hc : (∑ d, ∑ i ∈ R, P i d * cellCost D v ρ π d) ≤
      ∑ j, q j * residual v ρ π {j} := by
    calc
      _ ≤ ∑ d, q (D.owner d) * cellCost D v ρ π d := by
        refine sum_le_sum fun d _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mpr (dom d))
          (cellCost_nonneg D h v d)
      _ ≤ _ := by
        rw [← sum_fiberwise univ D.owner]
        refine sum_le_sum fun j _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (cellCost_sum_le D h v j) (hq j))
        rw [mul_sum]
        refine sum_le_sum fun d hd => ?_
        rw [(mem_filter.mp hd).2]
  rw [sum_add_distrib, hbase, sum_comm (s := R) (t := univ)]
  refine (add_le_add_left hc _).trans_eq ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp [q]
  ring

end Block
