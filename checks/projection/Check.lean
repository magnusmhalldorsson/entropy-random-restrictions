import Optimal.Field.Projected

open Finset ColoringFiveQuarters Potts Potts.Sampling Optimal.Field
namespace ProjectionCheck
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {β : Sym2 V → ℝ} {A : V → Finset ℕ} {q : ℕ} {w r : V → ℝ} {u : V → ℕ → ℝ}

-- Expand the leaf witness and spare budget used in Section 7. The exact
-- application must typecheck without adding any further hypotheses.
theorem statement
    (palette : ∀ i, A i ⊆ range q)
    (edges : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (positive : ∀ i, 0 < w i)
    (budget : ∀ i, w i ≤ ((A i).card : ℝ) - ∑ e ∈ G.incidenceFinset i, (1 - β e))
    (leaves : ∀ i, u i = 0 ∨ ∃ h : ℕ → ℝ,
      0 < r i ∧ w i = r i * (∑ a ∈ A i, h a) ∧
      (∀ a ∈ A i, 0 < h a) ∧
      (∀ a ∈ A i, ∃ v, G.Adj i v ∧ A v = {a} ∧ β s(i,v) = h a)) :
    let T := supp G β 0 A q
    let W := weight G β 0 A q
    let g := fun x : V → ℕ => ∑ i, u i (x i)
    (∑ x ∈ T, W x * g x ^ 2) - (∑ x ∈ T, W x * g x)^2 / (∑ x ∈ T, W x) ≤
      ∑ x ∈ T, W x * ∑ i, (u i (x i)) ^ 2 / r i :=
  Optimal.Field.projected palette edges positive budget leaves

-- On the augmented model the extra vertices have zero observable. Divide
-- by the partition function and extract the common rate on original sites.
theorem centered {κ : ℝ}
    (palette : ∀ i, A i ⊆ range q)
    (edges : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (positive : ∀ i, 0 < w i)
    (budget : ∀ i, w i ≤ effSpare G β A i)
    (leaves : HasLeaves G β A w r u)
    (rate : ∀ i, u i = 0 ∨ r i = κ) :
    let T := supp G β 0 A q
    let W := weight G β 0 A q
    let Z := ∑ x ∈ T, W x
    let g := fun x : V → ℕ => ∑ i, u i (x i)
    0 < Z → (∑ x ∈ T, W x * g x) = 0 →
    (∑ x ∈ T, W x * g x ^ 2) / Z ≤
      (1 / κ) * ((∑ x ∈ T, W x * ∑ i, (u i (x i)) ^ 2) / Z) := by
  intro T W Z g hZ hmean
  have hp : (∑ x ∈ T, W x * g x ^ 2) - (∑ x ∈ T, W x * g x)^2 / Z ≤
      ∑ x ∈ T, W x * ∑ i, (u i (x i)) ^ 2 / r i :=
    Optimal.Field.projected palette edges positive budget leaves
  rw [hmean, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at hp
  refine (div_le_div_of_nonneg_right hp hZ.le).trans_eq ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (· / Z)
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_left_comm (1 / κ)]
  apply congrArg (W x * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases rate i with he | he
  · simp [he]
  · rw [he, one_div, div_eq_mul_inv, mul_comm]

#print axioms Optimal.Field.projected
#print axioms statement
#print axioms centered
end ProjectionCheck
