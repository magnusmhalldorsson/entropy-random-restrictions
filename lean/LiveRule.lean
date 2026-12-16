import LiveAverage

/-!
# The coordinatewise rule implies the two universal inequalities

At each deletion the same upper bound B i j applies to every value
of the removed coordinate i. The column condition is the one in the
vertex-deletion induction. At component splits the parent's coefficient
at a site dominates its coefficient in the part containing that site.
-/
noncomputable section
namespace Live
open Finset ChoiceLaw EntropyBridge PairProjection Function
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

/-- Fixed terminal size, projection and cost as separate inequalities,
and optional independent splits. All subproofs are finite. -/
inductive Rule {A : Type} [Fintype A] [DecidableEq A] (m : ℝ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V], Model V A →
      (V → A) → ((V → A) → ℝ) → (V → ℝ) → Prop where
  | terminal {V : Type} [Fintype V] [DecidableEq V]
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C : V → ℝ)
      (small : (Fintype.card V : ℝ) ≤ m) (nonneg : ∀ i, 0 ≤ C i)
      (a : A) (valid : Terminal.Weighted μ a C) : Rule m M x μ C
  | step {V : Type} [Fintype V] [DecidableEq V]
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C r : V → ℝ)
      (C' : (i : V) → A → ↥(rest i) → ℝ)
      (hr : ∀ i, 0 ≤ r i) (budget : 1 < ∑ i, r i)
      (proj : Projection μ (fun i x => x i) r)
      (B : V → V → ℝ)
      (dom : ∀ (i : V) (a : A) (j : ↥(rest i)), C' i a j ≤ B i j)
      (drop : ∀ j, ∑ i ∈ rest j, r i * B i j ≤ ((∑ i, r i) - 1) * C j)
      (sub : ∀ i, 0 < r i → ∀ a, Rule m (induce M (rest i)) (restrict (rest i) x)
        (pin μ (rest i) (Function.update x i a)) (C' i a)) : Rule m M x μ C
  | split {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C : V → ℝ)
      (S : Fin q → Finset V) (p : Parts M S) (C' : (j : Fin q) → ↥(S j) → ℝ)
      (dom : ∀ j (i : S j), C' j i ≤ C i)
      (sub : ∀ j, Rule m (induce M (S j)) (restrict (S j) x)
        (pin μ (S j) x) (C' j)) : Rule m M x μ C

variable {M : Model V A} {x : V → A} {C r : V → ℝ} {μ : (V → A) → ℝ}
    {m : ℝ} {C' : (i : V) → A → ↥(rest i) → ℝ}

theorem cost_of_columns (x : V → A) (μ : (V → A) → ℝ)
    (hr : ∀ i, 0 ≤ r i) (B : V → V → ℝ)
    (dom : ∀ (i : V) (a : A) (j : ↥(rest i)), C' i a j ≤ B i j)
    (drop : ∀ j, ∑ i ∈ rest j, r i * B i j ≤ ((∑ i, r i) - 1) * C j) :
    Cost x μ C r C' := by
  intro ρ h _
  have hi (i : V) : (∑ a, marginal (fun z => z i) ρ a *
      loss (restrict (rest i) x) (pin μ (rest i) (update x i a))
        (pin ρ (rest i) (update x i a)) (C' i a)) ≤
      ∑ j ∈ rest i, B i j * site x μ ρ j := by
    let P := fun a => marginal (fun z => z i) ρ a
    let val := fun a => site (restrict (rest i) x) (pin μ (rest i) (update x i a))
        (pin ρ (rest i) (update x i a))
    change (∑ a, P a * ∑ j, C' i a j * val a j) ≤ _
    simp_rw [mul_sum]
    rw [sum_comm, sum_subtype (rest i) (p := (· ∈ rest i)) (fun _ => Iff.rfl)]
    refine sum_le_sum fun j _ => ?_
    rw [← average_site x i h j,mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_left_comm (B _ _)]
    have hs : Supported (pin ρ (rest i) (update x i a)) (pin μ (rest i) (update x i a)) := by
      rw [← rest_given,← rest_given]
      exact (h.given _ a).map _
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (dom i a j) (site_nonneg _ hs j)) ((h.map _).left a)
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hi i) (hr i)).trans ?_
  calc
    _ = ∑ j, (∑ i ∈ rest j, r i * B i j) * site x μ ρ j := by
      simp_rw [mul_sum, ← mul_assoc, sum_mul]
      refine sum_comm' fun i j => ?_
      simp only [rest,mem_erase]
      tauto
    _ ≤ _ := by
      unfold loss
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (drop j) (site_nonneg x h j)

theorem Rule.toProof (h : Rule m M x μ C) : Proof m M x μ C := by
  induction h with
  | terminal M x μ C small nonneg a valid =>
    exact Proof.terminal M x μ C small nonneg a valid
  | step M x μ C r C' hr budget proj B dom drop _ ih =>
    exact Proof.step M x μ C r C' hr budget proj (cost_of_columns x μ hr B dom drop) ih
  | split M x μ C S p C' dom _ ih =>
    refine Proof.split M x μ C S p C' ?_ ih
    refine (sum_le_sum (s := univ) fun j _ =>
      sum_le_sum (s := univ) fun i _ => dom j i).trans_eq ?_
    have h' (j) : ∑ i : ↥(S j), C i = ∑ i ∈ S j, C i :=
      (sum_subtype (S j) (p := (· ∈ S j)) (fun _ => Iff.rfl) C).symm
    simp_rw [h']
    rw [← sum_biUnion p.disjoint,p.cover]

end Live
