import Pinned

/-!
# From per-exterior rows to global tensorisation

Use the same regular or exceptional coefficient for every feasible exterior
of its collection. Different exceptional rows may use different coefficients.
The total charge at a regular site sums its contributions from all the rows.
-/
noncomputable section
namespace Global
open EntropyBridge Finset

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] {ρ π μ : Ω → ℝ}
  {S U T : Finset ι} {v : ι → Ω → X} {θ γ B : ℝ} {g : ι → ℝ} {a : ι → ι → ℝ}

def Regular (v : ι → Ω → X) (π : Ω → ℝ) (T : Finset ι) (g : ι → ℝ) : Prop :=
  ∀ y, 0 < marginal (outside v T) π y →
    ∀ τ, Supported τ (given (outside v T) π y) → (∑ x, τ x = 1) →
      kl τ (given (outside v T) π y) ≤
        ∑ j ∈ T, g j * residual v τ (given (outside v T) π y) {j}

def Exceptional (v : ι → Ω → X) (π : Ω → ℝ) (T : Finset ι) (i : ι) (a : ι → ℝ) : Prop :=
  ∀ y, 0 < marginal (outside v (insert i T)) π y →
    ∀ τ, Supported τ (given (outside v (insert i T)) π y) → (∑ x, τ x = 1) →
      kl (marginal (v i) τ) (marginal (v i) (given (outside v (insert i T)) π y)) ≤
        ∑ j ∈ insert i T, a j * residual v τ (given (outside v (insert i T)) π y) {j}

def goodCharge (T : Finset ι) (g : ι → ℝ) (j : ι) : ℝ :=
  if j ∈ T then g j else 0

def badCharge (U T : Finset ι) (a : ι → ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ U \ T, if j ∈ insert i T then a i j else 0

/-- Average an arbitrary per-exterior row under the competitor. -/
theorem average_row (h : Supported ρ π) (v : ι → Ω → X) (T : Finset ι)
    (g : ι → ℝ) (F : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (row : ∀ y, 0 < marginal (outside v T) π y →
      ∀ τ, Supported τ (given (outside v T) π y) → (∑ x, τ x = 1) →
        F τ (given (outside v T) π y) ≤
          ∑ j ∈ T, g j * residual v τ (given (outside v T) π y) {j}) :
    (∑ y, marginal (outside v T) ρ y * F (given (outside v T) ρ y) (given (outside v T) π y)) ≤
      ∑ j ∈ T, g j * residual v ρ π {j} := by
  let f := outside v T
  have hcost : (∑ y, marginal f ρ y *
      ∑ j ∈ T, g j * residual v (given f ρ y) (given f π y) {j}) =
      ∑ j ∈ T, g j * residual v ρ π {j} := by
    simp only [mul_sum, mul_left_comm (marginal f ρ _) (g _)]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum]
    exact congrArg (fun t => g j * t) (average_residual h v (singleton_subset_iff.mpr hj))
  rw [← hcost]
  apply sum_le_sum
  intro y _
  rcases ((h.map f).left y).eq_or_lt with hz | hy
  · change marginal f ρ y * _ ≤ _
    rw [← hz, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left
    (row y ((h.map f).support y hy) _ (h.given f y) (given_sum _ _ hy)) hy.le

theorem average_regular (h : Supported ρ π) (ht : T ⊆ S) (row : Regular v π T g) :
    residual v ρ π T ≤ ∑ j ∈ S, goodCharge T g j * residual v ρ π {j} := by
  rw [show residual v ρ π T = _ from kl_conditional h (outside v T)]
  apply (average_row h v T g kl row).trans_eq
  simp only [goodCharge, ite_mul, zero_mul, ← sum_filter]
  rw [filter_mem_eq_inter, inter_eq_right.mpr ht]

theorem average_exceptional (h : Supported ρ π) (ht : T ⊆ U) (hu : U ⊆ S)
    (row : ∀ i ∈ U \ T, Exceptional v π T i (a i)) :
    (∑ i ∈ U \ T, (residual v ρ π (insert i T) - residual v ρ π T)) ≤
      ∑ j ∈ S, badCharge U T a j * residual v ρ π {j} := by
  simp only [badCharge, sum_mul]
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro i hi
  obtain ⟨hiu, hit⟩ := mem_sdiff.mp hi
  have hs : insert i T ⊆ S := insert_subset (hu hiu) (ht.trans hu)
  have hd := residual_drop h v (insert i T) i
  rw [erase_insert hit] at hd
  rw [hd]
  apply (average_row h v (insert i T) (a i)
    (fun τ ν => kl (marginal (v i) τ) (marginal (v i) ν)) (row i hi)).trans_eq
  simp only [ite_mul, zero_mul, ← sum_filter]
  rw [filter_mem_eq_inter, inter_eq_right.mpr hs]

/-- An intermediate interface for assembling conditional local comparisons.
It permits any common upper bounds on the regular column totals and on each
exceptional row, uniformly over the exterior for the tested collection. -/
structure RowTest (v : ι → Ω → X) (S : Finset ι) (π : Ω → ℝ) (θ γ B : ℝ) where
  w : Finset ι → ℝ
  T : Finset ι → Finset ι
  g : Finset ι → ι → ℝ
  a : Finset ι → ι → ι → ℝ
  nonneg : ∀ U, 0 ≤ w U
  support : ∀ U, 0 < w U → U ⊆ S
  subset : ∀ U, 0 < w U → T U ⊆ U
  charge : ∀ U, 0 < w U → ∀ i ∈ U \ T U, ∀ j ∈ insert i (T U), 0 ≤ a U i j
  diagonal : 0 < w S → ∀ i ∈ S \ T S, 1 ≤ a S i i
  regular_budget : ∀ j ∈ S, ∑ U, w U * goodCharge (T U) (g U) j ≤ B
  exceptional_budget : ∀ j ∈ S, ∑ U, w U * badCharge U (T U) (a U) j ≤ γ * θ
  retention : ∀ ρ, Supported ρ π → (∑ x, ρ x) = 1 →
    θ * kl ρ π ≤ ∑ U, w U * residual v ρ π U
  regular : ∀ U, 0 < w U → Regular v π (T U) (g U)
  exceptional : ∀ U, 0 < w U → ∀ i ∈ U \ T U, Exceptional v π (T U) i (a U i)

theorem bad_nonneg (t : RowTest v S π θ γ B) (hu : 0 < t.w U) (j : ι) :
    0 ≤ badCharge U (t.T U) (t.a U) j :=
  sum_nonneg fun i hi => by
    split
    · exact t.charge U hu i hi j ‹_›
    · exact le_rfl

theorem bad_diagonal (t : RowTest v S π θ γ B) (hu : 0 < t.w S)
    {i : ι} (hi : i ∈ S \ t.T S) :
    1 ≤ badCharge S (t.T S) (t.a S) i := by
  have hdiag : 1 ≤ if i ∈ insert i (t.T S) then t.a S i i else 0 := by
    simpa using t.diagonal hu i hi
  exact hdiag.trans (single_le_sum (f := fun k =>
    if i ∈ insert k (t.T S) then t.a S k i else 0) (fun k hk => by
      dsimp only
      split
      · exact t.charge S hu k hk i ‹_›
      · exact le_rfl) hi)

/-- Aggregation to the exact global test. Ignore charges at sets of
probability zero, where even the choice of the partition is immaterial. -/
def RowTest.toTest (t : RowTest v S π θ γ B) : Test v S π θ γ B where
  w := t.w
  T := t.T
  g U := goodCharge (t.T U) (t.g U)
  b U j := if 0 < t.w U then badCharge U (t.T U) (t.a U) j else 0
  nonneg := t.nonneg
  support := t.support
  subset := t.subset
  charge U j := by
    split
    · exact bad_nonneg t ‹_› j
    · exact le_rfl
  diagonal hu i hi := by
    rw [if_pos hu]
    exact bad_diagonal t hu hi
  regular_budget := t.regular_budget
  exceptional_budget j hj := by
    apply le_trans _ (t.exceptional_budget j hj)
    apply sum_le_sum
    intro U _
    rcases (t.nonneg U).eq_or_lt with hz | hu
    · simp [← hz]
    · rw [if_pos hu]
  retention := t.retention
  regular _ h _ U hu := average_regular h ((t.subset U hu).trans (t.support U hu)) (t.regular U hu)
  exceptional _ h _ U hu := by
    simp only [if_pos hu]
    exact average_exceptional h (t.subset U hu) (t.support U hu) (t.exceptional U hu)

theorem row_tensorisation (v : ι → Ω → X) (μ : Ω → ℝ)
    (hθ : 0 < θ) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B)
    (tests : ∀ S π, Pin v μ S π → RowTest v S π θ γ B) :
    ∀ S π, Pin v μ S π → AT v S π (max 1 (B / ((1 - γ) * θ))) :=
  pinned_tensorisation v μ hθ hγ hγ' hB (fun S π hp => (tests S π hp).toTest)

end Global
