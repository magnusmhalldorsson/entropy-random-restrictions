import GibbsEdge

/-!
# The Gibbs identities from the reciprocal-pair weight

A configuration assigns each free person one of B labels. Each live
neighbour has a distinct label at that person. All other labels are
unrewarded choices, including abstention or choosing a pinned abstainer.
The weight is R for each unordered pair that chooses each other.
-/
noncomputable section
namespace ChoiceLaw
open Finset Real Function

structure Model (V A : Type) [Fintype A] where
  N : V → Finset V
  label : V → V → A
  simple : ∀ i, i ∉ N i
  symm : ∀ i j, j ∈ N i → i ∈ N j
  degree : ∀ i, ((N i).card : ℝ) ≤ (Fintype.card A : ℝ) - 1
  distinct : ∀ i, ∀ j ∈ N i, ∀ k ∈ N i, label i j = label i k → j = k

namespace Model
variable {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
variable (M : Model V A)

def X (i j : V) (x : V → A) : ℝ :=
  if j ∈ M.N i ∧ x i = M.label i j then 1 else 0

theorem X_edge {i j : V} (h : j ∈ M.N i) (x : V → A) :
    M.X i j x = if x i = M.label i j then 1 else 0 := by simp [X,h]

theorem X_binary (i j : V) (x : V → A) : M.X i j x = 0 ∨ M.X i j x = 1 := by
  unfold X
  split <;> simp

theorem X_update {i k : V} (h : k ≠ i) (j : V) (a : A) (x : V → A) :
    M.X k j (update x i a) = M.X k j x := by simp [X, update_of_ne h]

variable [Fintype V]

def row (i : V) (x : V → A) : ℝ := ∑ j, M.X i j x * M.X j i x

def count (x : V → A) : ℝ := ∑ i, M.row i x

/-- Each rewarded pair is counted twice in the sum over rows. -/
def weight (R : ℝ) (x : V → A) : ℝ := exp (log R * (M.count x / 2))

theorem row_at {i j : V} (h : j ∈ M.N i) {x : V → A} (hx : x i = M.label i j) :
    M.row i x = M.X j i x := by
  unfold row
  rw [sum_eq_single j]
  · simp [X_edge M h x, hx]
  · intro k _ hkj
    have hn : ¬ (k ∈ M.N i ∧ x i = M.label i k) :=
      fun hc => hkj (M.distinct i k hc.1 j h (hc.2.symm.trans hx))
    simp [X, hn]
  · simp

theorem row_binary (i : V) (x : V → A) : M.row i x = 0 ∨ M.row i x = 1 := by
  by_cases he : ∃ j, j ∈ M.N i ∧ x i = M.label i j
  · obtain ⟨j,hj,hx⟩ := he
    rw [M.row_at hj hx]
    exact M.X_binary j i x
  · left
    apply sum_eq_zero
    intro j _
    simp [X, show ¬ (j ∈ M.N i ∧ x i = M.label i j) from fun h => he ⟨j,h⟩]

theorem count_update (i : V) (a : A) (x : V → A) :
    M.count (update x i a) - M.count x =
      2 * (M.row i (update x i a) - M.row i x) := by
  let y := update x i a
  let D := fun j => M.X i j y * M.X j i y - M.X i j x * M.X j i x
  have hi : D i = 0 := by simp [D, X, M.simple i]
  have hr : ∑ j, D j = M.row i y - M.row i x := by
    unfold D row
    rw [sum_sub_distrib]
  have he : ∑ j ∈ univ.erase i, (M.row j y - M.row j x) = ∑ j ∈ univ.erase i, D j := by
    apply sum_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    unfold row
    rw [← sum_sub_distrib, sum_eq_single i]
    · unfold D
      ring
    · intro k _ hki
      simp [y, M.X_update hji, M.X_update hki]
    · simp
  unfold count
  rw [← sum_sub_distrib, ← sum_erase_add _ _ (mem_univ i)]
  change (∑ j ∈ univ.erase i, (M.row j y - M.row j x)) + _ = _
  rw [he]
  rw [← sum_erase_add _ _ (mem_univ i), hi, add_zero] at hr
  rw [hr]
  dsimp [y]
  ring

def outside (R : ℝ) (i : V) (x : V → A) : ℝ :=
  exp (log R * (M.count x / 2 - M.row i x))

theorem weight_update {R : ℝ} (hR : 1 ≤ R) (i : V) (a : A) (x : V → A) :
    M.weight R (update x i a) =
      M.outside R i x * (1 + (R-1) * M.row i (update x i a)) := by
  have he : M.count (update x i a) / 2 =
      (M.count x / 2 - M.row i x) + M.row i (update x i a) := by
    linarith only [M.count_update i a x]
  unfold weight outside
  rw [he, mul_add, Real.exp_add]
  rcases M.row_binary i (update x i a) with h | h
  · simp [h]
  · simp [h, Real.exp_log (show 0 < R by linarith)]

theorem row_sum (i : V) (x : V → A) :
    ∑ a, M.row i (update x i a) = GibbsEdge.incoming M.N M.X i x := by
  unfold row
  rw [sum_comm]
  unfold GibbsEdge.incoming
  apply Eq.symm
  rw [← sum_subset (subset_univ (M.N i)) (f := fun j =>
    ∑ a, M.X i j (update x i a) * M.X j i (update x i a))
    (by intro j _ hj; simp [X, hj])]
  apply sum_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => M.simple i (h ▸ hj)
  simp [M.X_edge hj, M.X_update hji]

omit [Fintype V] in
theorem incoming_update (i : V) (a : A) (x : V → A) :
    GibbsEdge.incoming M.N M.X i (update x i a) = GibbsEdge.incoming M.N M.X i x := by
  apply sum_congr rfl
  intro j hj
  exact M.X_update (fun h : j = i => M.simple i (h ▸ hj)) i a x

theorem weight_sum {R : ℝ} (hR : 1 ≤ R) (i : V) (x : V → A) :
    ∑ a, M.weight R (update x i a) = M.outside R i x *
      (Fintype.card A + (R-1) * GibbsEdge.incoming M.N M.X i x) := by
  simp_rw [M.weight_update hR]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, M.row_sum]
  simp

theorem forced_sum {R : ℝ} (hR : 1 ≤ R) {i j : V} (hij : j ∈ M.N i) (x : V → A) :
    ∑ a, M.weight R (update x i a) * M.X i j (update x i a) =
      M.outside R i x * (1 + (R-1) * M.X j i x) := by
  have hji : j ≠ i := fun h => M.simple i (h ▸ hij)
  rw [sum_eq_single (M.label i j)]
  · rw [M.weight_update hR, M.row_at hij (update_self _ _ _), M.X_update hji]
    simp [M.X_edge hij]
  · intro a _ ha
    simp [M.X_edge hij, ha]
  · simp

omit [DecidableEq A] in
/-- Swapping the free input label and the current coordinate is an involution. -/
theorem swap_sum (i : V) (g : (V → A) → ℝ) :
    ∑ x : V → A, ∑ a, g (update x i a) = (Fintype.card A : ℝ) * ∑ x, g x := by
  let s := fun p : (V → A) × A => (update p.1 i p.2, p.1 i)
  have hs : Involutive s := by
    intro p
    simp [s, update_idem]
  let e : ((V → A) × A) ≃ ((V → A) × A) := ⟨s,s,hs,hs⟩
  have he := Equiv.sum_comp e (fun p => g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa [e,s,← mul_sum] using he

variable [Nonempty A]

theorem weighted_identity {R : ℝ} (hR : 1 ≤ R) {i j : V} (hij : j ∈ M.N i)
    (f : (V → A) → ℝ) (hf : ∀ x a, f (update x i a) = f x) :
    ∑ x, M.weight R x * (M.X i j x * f x) =
    ∑ x, M.weight R x * (GibbsEdge.localProb (Fintype.card A) R M.N M.X i j x * f x) := by
  have hji : j ≠ i := fun h => M.simple i (h ▸ hij)
  have hB : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ hB.ne'
  rw [← swap_sum i, ← swap_sum i]
  apply sum_congr rfl
  intro x _
  have ht : 0 ≤ GibbsEdge.incoming M.N M.X i x := by
    apply sum_nonneg
    intro k _
    rcases M.X_binary k i x with h | h <;> simp [h]
  have hd : 0 < (Fintype.card A : ℝ) + (R-1) * GibbsEdge.incoming M.N M.X i x :=
    add_pos_of_pos_of_nonneg hB (mul_nonneg (sub_nonneg.mpr hR) ht)
  simp only [hf, GibbsEdge.localProb, M.X_update hji, M.incoming_update, ← mul_assoc,
    ← sum_mul]
  rw [M.forced_sum hR hij, M.weight_sum hR]
  field_simp

def Z (R : ℝ) : ℝ := ∑ x, M.weight R x

def prob (R : ℝ) (x : V → A) : ℝ := M.weight R x / M.Z R

theorem Z_pos (R : ℝ) : 0 < M.Z R :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem identity {R : ℝ} (hR : 1 ≤ R) {i j : V} (hij : j ∈ M.N i)
    (f : (V → A) → ℝ) (hf : ∀ x a, f (update x i a) = f x) :
    ∑ x, M.prob R x * (M.X i j x * f x) =
    ∑ x, M.prob R x * (GibbsEdge.localProb (Fintype.card A) R M.N M.X i j x * f x) := by
  simp only [prob, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  exact congrArg (fun t => t * (M.Z R)⁻¹) (M.weighted_identity hR hij f hf)

/-- The finite Gibbs law with no additional probabilistic hypotheses. -/
def law (R : ℝ) (hR : 1 ≤ R) : GibbsEdge.Law (V → A) V (Fintype.card A) R where
  w := M.prob R
  N := M.N
  X := M.X
  simple := M.simple
  symm := M.symm
  degree := M.degree
  binary := M.X_binary
  nonneg := fun x => div_nonneg (exp_pos _).le (M.Z_pos R).le
  total := by
    unfold prob
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (M.Z_pos R).ne'
  spec := by
    intro i j hij
    simpa only [mul_one] using M.identity hR hij (fun _ => 1) (fun _ _ => rfl)
  spec_pair := by
    intro i j l m hij hli
    exact M.identity hR hij (M.X l m) (fun x a => M.X_update hli m a x)

end Model
end ChoiceLaw
