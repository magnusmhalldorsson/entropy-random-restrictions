import TreeBlocks
open Finset EntropyBridge SpectralEntropy
open scoped Classical
/-! # A multiplicative upper estimate across a weak Potts cut
Under a pin leaving a site i and a block F, the conditional probability
of any symbol at i increases by a factor of at most 1 + 4d over its marginal
when d is the total influence from F and d ≤ 1/8. Zeros are allowed. This
uses both the change of normaliser and the expected agreement product. -/
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

open Sweep

lemma denom_loss (i : V) (x y : V → ℕ) (U : Finset V)
    (he : ∀ j ∉ U, x j = y j) :
    M.denom i x - M.denom i y ≤ ∑ j ∈ U, M.loss i j := by
  unfold denom
  rw [← sum_sub_distrib]
  have hs (a : ℕ) (ha : a ∈ M.A i) :
      M.score i x a - M.score i y a ≤ ∑ j ∈ U, if y j = a then M.loss i j else 0 := by
    have h (B : Finset V) : 1 - ∏ j ∈ B, M.agreeFactor i j a y ≤
        ∑ j ∈ B, if y j = a then M.loss i j else 0 := by
      induction B using Finset.induction_on with
      | empty => simp
      | @insert j B hj ih =>
        have h1 : 1 - M.agreeFactor i j a y = if y j = a then M.loss i j else 0 := by
          by_cases he : y j = a <;> by_cases hg : G.Adj i j <;> simp [loss,agreeFactor,he,hg]
        have h2 : (∏ k ∈ B, M.agreeFactor i k a y) ≤ 1 :=
          prod_le_one (fun k _ => (M.factor_bounds i k a y).1)
            fun k _ => (M.factor_bounds i k a y).2
        rw [prod_insert hj, sum_insert hj, ← h1]
        nlinarith [(M.factor_bounds i j a y).2]
    let r := M.w i a * ∏ j ∈ Uᶜ, M.agreeFactor i j a x
    have hr : 0 ≤ r := mul_nonneg (M.fields i _ ha).1.le
      (prod_nonneg fun j _ => (M.factor_bounds _ _ _ _).1)
    have hr' : r ≤ 1 := (mul_le_of_le_one_right (M.fields i _ ha).1.le
      (prod_le_one (fun j _ => (M.factor_bounds i j a x).1)
        (fun j _ => (M.factor_bounds i j a x).2))).trans (M.fields _ _ ha).2
    have h1 : M.score i x a ≤ r := by
      apply mul_le_mul_of_nonneg_left _ (M.fields i _ ha).1.le
      exact prod_le_prod_of_subset_of_le_one (subset_univ _)
        (fun j _ => (M.factor_bounds i j a x).1) (fun j _ _ => (M.factor_bounds i j a x).2)
    have h2 : M.score i y a = r * ∏ j ∈ U, M.agreeFactor i j a y := by
      have hh : (∏ j ∈ Uᶜ, M.agreeFactor i j a y) = ∏ j ∈ Uᶜ, M.agreeFactor i j a x :=
        prod_congr rfl fun j hj => by simp only [agreeFactor,he _ (mem_compl.mp hj)]
      unfold score r
      rw [← prod_mul_prod_compl U,hh,mul_comm (∏ j ∈ U, _),mul_assoc]
    have h3 : (∏ j ∈ U, M.agreeFactor i j a y) ≤ 1 :=
      prod_le_one (fun j _ => (M.factor_bounds i j a y).1) fun j _ => (M.factor_bounds i j a y).2
    nlinarith [h U]
  refine (sum_le_sum hs).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact (M.loss_bounds i j).1

lemma sharp_compare (i : V) (a : ℕ) (x y : V → ℕ) (U : Finset V)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd2 : (∑ j ∈ U, M.loss i j) ≤ d * S)
    (he : ∀ j ∉ U, x j = y j) :
    (1-d) * M.kernel i y a * (∏ j ∈ U, M.agreeFactor i j a x) ≤ M.kernel i x a := by
  have hk : 0 ≤ 1-d := by linarith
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
    have hd : (1-d) * M.denom i x ≤ M.denom i y := by
      have hs : S ≤ M.denom i x :=
        (le_sub_iff_add_le'.mpr (M.surplus i)).trans (M.denom_bounds i x).1
      linarith [M.denom_loss i x y U he, mul_le_mul_of_nonneg_left hs hd0]
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (M.denom_pos i y) (M.denom_pos i x)]
    calc
      _ = M.score i y a * L * ((1-d) * M.denom i x) := by unfold L; ring
      _ ≤ _ := mul_le_mul hsc hd (mul_nonneg hk (M.denom_pos i x).le) (M.score_bounds _ _ _ h).1
  · simp

variable {M} {U : Finset V} {π : M.State → ℝ}
lemma tight (hp : Global.Pin M.site M.law U π) (i : V) (hi : i ∈ U)
    {d : ℝ} (hd : (∑ j ∈ U, M.loss i j) = d * S) (hd0 : 0 ≤ d) (hd1 : d ≤ 1/8)
    (a : Fin q) (z : M.State) (hz : 0 < π z) :
    M.kernel i z.val a.val ≤ (1+4*d) * marginal (M.site i) π a := by
  have hh (B : Finset V) : 1 - ∑ j ∈ B, M.loss i j / S ≤
      ∏ j ∈ B, (1 - M.loss i j / max 1 S) := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert j B hj ih =>
      rw [sum_insert hj,prod_insert hj]
      have h0 := (M.loss_bounds i j).1
      have h1 := div_le_div_of_nonneg_left h0 M.slack (le_max_right 1 S)
      have h2 : 0 ≤ ∑ j ∈ B, M.loss i j / S :=
        sum_nonneg fun j _ => div_nonneg (M.loss_bounds _ _).1 M.slack.le
      have h3 := mul_le_mul_of_nonneg_left ih
        ((Real.exp_pos _).le.trans (M.factor_lower i j))
      nlinarith [mul_nonneg (div_nonneg h0 (M.slack.le.trans (le_max_right 1 S))) h2]
  have h := (hh U).trans (product_average hp i a U (Subset.refl U))
  rw [← sum_div,hd,mul_div_cancel_right₀ _ M.slack.ne'] at h
  have hm := M.kernel_nonneg i z.val a.val
  have hq : (1-d) * M.kernel i z.val a.val * (1-d) ≤ marginal (M.site i) π a := by
    rw [marginal_kernel hp hi a]
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg (by linarith) hm)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    rcases (Global.pin_nonneg (fun y => (M.law_pos y).le) hp x).eq_or_lt with he|he
    · rw [← he, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (M.sharp_compare i a.val x.val z.val U hd0
      (by linarith) hd.le (fun j hj => (M.agree U x z).mp
        (Global.pin_fixed hp x z he hz) j (mem_compl.mpr hj))) he.le
  have h4 : 1 ≤ (1+4*d)*(1-d)*(1-d) := by nlinarith [sq_nonneg d, pow_nonneg hd0 3]
  exact le_trans (le_mul_of_one_le_left hm h4) ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 1+4*d)))

lemma block_dom {i : V} {F : Finset V} (hp : Global.Pin M.site M.law (insert i F) π)
    (hi : i ∉ F) (hd : Sweep.edge M.influence F i ≤ 1/8)
    (f : Fin q → (V → Option (Fin q)) → ℝ) (hf : ∀ a y, 0 ≤ f a y) :
    ∑ x, π x * f (M.site i x) (outside M.site {i} x) ≤
      (1+4*Sweep.edge M.influence F i) *
        ∑ a, marginal (M.site i) π a * ∑ y, marginal (outside M.site {i}) π y * f a y := by
  let d := Sweep.edge M.influence F i
  have he : (∑ j ∈ insert i F, M.loss i j) = d * S := by
    unfold d Sweep.edge
    simp_rw [M.influence_symm _ i]
    rw [sum_insert hi,sum_mul]
    simp [loss, influence, M.slack.ne']
  have h0 := edge_nn M.corollary_five_inputs.positive F i
  have hn := Global.pin_nonneg (fun y => (M.law_pos y).le) hp
  let R := fun a (x : M.State) => f a (outside M.site {i} x)
  have hsum : (∑ x, π x * f (M.site i x) (outside M.site {i} x)) =
      ∑ a, ∑ x, π x * (if M.site i x = a then R a x else 0) := by
    rw [sum_comm]
    simp [R]
  rw [hsum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [resample hp (mem_insert_self i F) a (R a) (fun x y h => congrArg (f a) h),
    marginal_test,← mul_assoc,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm ((1+4*Sweep.edge M.influence F i)*marginal (M.site i) π a)]
  rcases (hn x).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tight hp i (mem_insert_self _ _) he h0 hd a x hz)
      (hf a (outside M.site {i} x))) hz.le
end WeightedPotts.Model
