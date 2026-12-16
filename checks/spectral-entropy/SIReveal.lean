import SIBase

/-! # A deterministic reveal order depending on the current conditional laws

For a fixed bounded test, keep one budget per original coordinate. At any
history the sum of the current one-step costs is at most the sum of the
remaining budgets. Hence some site can be revealed within its budget.
Apply the recursion separately after every positive-probability outcome.
-/
namespace SpectralEntropy
open Finset
variable {ι Y P : Type} [DecidableEq ι] [Fintype Y]

/-- A history may be represented by the current reference and tilted laws.
The function D is the conditional KL divergence, E the difference in
conditional expectations, and b the fixed original second-moment budgets.
The one-step inequality includes the KL chain rule term. -/
theorem adaptive_reveal
    (valid : Finset ι → P → Prop)
    (child : P → ι → Y → P) (prob : P → ι → Y → ℝ)
    (D E : P → ℝ) (b : ι → ℝ) (cost : Finset ι → P → ι → ℝ) (t : ℝ)
    (leaf : ∀ p, valid ∅ p → t * E p ≤ D p)
    (budget : ∀ U p, valid U p → (∑ i ∈ U, cost U p i) ≤ ∑ i ∈ U, b i)
    (step : ∀ U p, valid U p → ∀ i ∈ U,
       (∀ y, 0 ≤ prob p i y) ∧ (∑ y, prob p i y) = 1 ∧
       (∀ y, 0 < prob p i y → valid (U.erase i) (child p i y)) ∧
       t * E p - D p ≤ cost U p i +
         ∑ y, prob p i y * (t * E (child p i y) - D (child p i y)))
    (U : Finset ι) (p : P) (hv : valid U p) :
    t * E p - D p ≤ ∑ i ∈ U, b i := by
  induction U using Finset.strongInductionOn generalizing p with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with he|hne
    · subst U
      rw [sum_empty]
      exact sub_nonpos.mpr (leaf p hv)
    obtain ⟨i, hi, hc⟩ : ∃ i ∈ U, cost U p i ≤ b i := by
      by_contra! h
      exact (not_lt_of_ge (budget U p hv)) (sum_lt_sum_of_nonempty hne h)
    obtain ⟨hp,hn,hh,hs⟩ := step U p hv i hi
    refine hs.trans ?_
    have hrest : (∑ y, prob p i y * (t * E (child p i y) - D (child p i y))) ≤
        ∑ j ∈ U.erase i, b j := by
      calc
        _ ≤ ∑ y, prob p i y * ∑ j ∈ U.erase i, b j := by
            apply sum_le_sum
            intro y _
            rcases (hp y).eq_or_lt with hz|hz
            · rw [← hz, zero_mul, zero_mul]
            exact mul_le_mul_of_nonneg_left
              (ih _ (erase_ssubset hi) _ (hh y hz)) hz.le
        _ = _ := by rw [← sum_mul, hn, one_mul]
    exact (add_le_add hc hrest).trans_eq (add_sum_erase _ _ hi)

end SpectralEntropy
