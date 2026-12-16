import PottsSpace
/-! # One-site weights and uniform denominator bounds -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

def loss (i j : V) : ℝ := if G.Adj i j then 1 - M.β s(i,j) else 0
def agreeFactor (i j : V) (a : ℕ) (x : V → ℕ) : ℝ :=
  if G.Adj i j ∧ x j = a then M.β s(i,j) else 1
def score (i : V) (x : V → ℕ) (a : ℕ) :=
  M.w i a * ∏ j, M.agreeFactor i j a x
def denom (i : V) (x : V → ℕ) := ∑ a ∈ M.A i, M.score i x a
def kernel (i : V) (x : V → ℕ) (a : ℕ) :=
  if a ∈ M.A i then M.score i x a / M.denom i x else 0

lemma loss_bounds (i j) : 0 ≤ M.loss i j ∧ M.loss i j ≤ (1-η) * max 1 S := by
  unfold loss
  split
  · exact ⟨sub_nonneg.mpr (M.edges i j ‹_›).2, M.penalty i j ‹_›⟩
  · exact ⟨le_rfl,mul_nonneg (sub_nonneg.mpr M.eta_lt.le) (le_max_of_le_left zero_le_one)⟩

lemma factor_bounds (i j a x) : 0 ≤ M.agreeFactor i j a x ∧ M.agreeFactor i j a x ≤ 1 := by
  unfold agreeFactor
  split_ifs with h
  · exact M.edges i j h.1
  · exact ⟨zero_le_one,le_rfl⟩

lemma score_bounds (i x a) (ha : a ∈ M.A i) :
    0 ≤ M.score i x a ∧ M.score i x a ≤ M.w i a := by
  have hw := (M.fields i a ha).1.le
  have hn : ∀ j ∈ (univ : Finset V), 0 ≤ M.agreeFactor i j a x :=
    fun j _ => (M.factor_bounds i j a x).1
  exact ⟨mul_nonneg hw (prod_nonneg hn),mul_le_of_le_one_right hw
    (prod_le_one hn fun j _ => (M.factor_bounds i j a x).2)⟩

lemma score_loss (i x a) (ha : a ∈ M.A i) :
    M.w i a - M.score i x a ≤ ∑ j, if x j = a then M.loss i j else 0 := by
  have hu (U : Finset V) : 1 - ∏ j ∈ U, M.agreeFactor i j a x ≤
      ∑ j ∈ U, if x j = a then M.loss i j else 0 := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert j U hj ih =>
      have h1 : 1 - M.agreeFactor i j a x = if x j = a then M.loss i j else 0 := by
        by_cases he : x j = a <;> by_cases hg : G.Adj i j <;> simp [loss,agreeFactor,he,hg]
      have h2 : (∏ k ∈ U, M.agreeFactor i k a x) ≤ 1 :=
        prod_le_one (fun k _ => (M.factor_bounds i k a x).1)
          fun k _ => (M.factor_bounds i k a x).2
      rw [prod_insert hj, sum_insert hj, ← h1]
      nlinarith [(M.factor_bounds i j a x).2]
  have hprod : (∏ k, M.agreeFactor i k a x) ≤ 1 :=
    prod_le_one (fun k _ => (M.factor_bounds i k a x).1)
      fun k _ => (M.factor_bounds i k a x).2
  unfold score
  nlinarith [hu univ, (M.fields i a ha).2]

lemma denom_bounds (i x) : total M.A M.w i - degree G M.β i ≤ M.denom i x ∧
    M.denom i x ≤ total M.A M.w i := by
  refine ⟨sub_le_comm.mp ?_, sum_le_sum fun a ha => (M.score_bounds i x a ha).2⟩
  unfold total denom
  rw [← sum_sub_distrib, degree_eq]
  refine (sum_le_sum (fun a ha => M.score_loss i x a ha)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  change (∑ a ∈ M.A i, if x j = a then M.loss i j else 0) ≤ M.loss i j
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact (M.loss_bounds i j).1

lemma denom_pos (i x) : 0 < M.denom i x :=
  lt_of_lt_of_le M.slack ((le_sub_iff_add_le'.mpr (M.surplus i)).trans (M.denom_bounds i x).1)

lemma kernel_nonneg (i x a) : 0 ≤ M.kernel i x a := by
  unfold kernel
  split_ifs with h
  · exact div_nonneg (M.score_bounds i x a h).1 (M.denom_pos i x).le
  · exact le_rfl

lemma kernel_cap (i x a) : M.kernel i x a ≤ 1 / max 1 S := by
  have hd := M.denom_pos i x
  unfold kernel
  split_ifs with h
  · have hs : S ≤ M.denom i x :=
      (le_sub_iff_add_le'.mpr (M.surplus i)).trans (M.denom_bounds i x).1
    have hw := (M.score_bounds i x a h).2.trans (M.fields i a h).2
    have hx : M.score i x a ≤ M.denom i x :=
      single_le_sum (fun b hb => (M.score_bounds i x b hb).1) h
    rcases le_total S 1 with he|he
    · rw [max_eq_left he, div_one]
      exact (div_le_one hd).mpr hx
    · rw [max_eq_right he]
      exact (div_le_div_of_nonneg_right hw hd.le).trans (one_div_le_one_div_of_le M.slack hs)
  · exact div_nonneg zero_le_one (le_max_of_le_left zero_le_one)

/-- A change of the free exterior costs at most the factors at the new
exterior and the ratio of the two normalisers. -/
lemma kernel_compare (i : V) (a : ℕ) (x y : V → ℕ) (U : Finset V)
    (he : ∀ j ∉ U, x j = y j) :
    κ δ * M.kernel i y a * (∏ j ∈ U, M.agreeFactor i j a x) ≤ M.kernel i x a := by
  have hk := M.data.rate
  let L := ∏ j ∈ U, M.agreeFactor i j a x
  have hl : 0 ≤ L := prod_nonneg fun j _ => (M.factor_bounds i j a x).1
  unfold kernel
  split_ifs with h
  · have hsc : M.score i y a * L ≤ M.score i x a := by
      have heq : (∏ j ∈ Uᶜ, M.agreeFactor i j a y) = ∏ j ∈ Uᶜ, M.agreeFactor i j a x := by
        exact prod_congr rfl fun j hj => by simp only [agreeFactor, he j (mem_compl.mp hj)]
      have hr : (∏ j, M.agreeFactor i j a y) ≤ ∏ j ∈ Uᶜ, M.agreeFactor i j a x := by
        rw [← heq]
        exact prod_le_prod_of_subset_of_le_one (subset_univ _)
          (fun j _ => (M.factor_bounds i j a y).1) fun j _ _ => (M.factor_bounds i j a y).2
      unfold score
      rw [mul_assoc, ← prod_mul_prod_compl U (fun j => M.agreeFactor i j a x), mul_comm _ L]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hl) (M.fields _ _ h).1.le
    have hd : κ δ * M.denom i x ≤ M.denom i y :=
      (mul_le_mul_of_nonneg_left (M.denom_bounds i x).2 hk.le).trans
        ((M.data.spare i).trans (M.denom_bounds i y).1)
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (M.denom_pos i y) (M.denom_pos i x)]
    calc
      _ = M.score i y a * L * (κ δ * M.denom i x) := by unfold L; ring
      _ ≤ _ := mul_le_mul hsc hd (mul_pos hk (M.denom_pos i x)).le (M.score_bounds _ _ _ h).1
  · simp

end WeightedPotts.Model
