import History

/-!
# Local costs and the two comparisons for Proposition 4

The output symbol is held fixed through the comparison with the updated
law. This retains the dependency needed when costs are grouped into cells.
-/
noncomputable section
namespace Block
open EntropyBridge Finset LocalComparison

variable {Ω B A : Type*} [Fintype Ω] [Fintype B] [DecidableEq B] [DecidableEq A]
  {ρ π : Ω → ℝ}

def expense (v : B → Ω → A) (ρ π : Ω → ℝ) (i : B) (a : A) :=
  ∑ x with v i x = a, cost (ρ x) (updated v ρ π i x)

theorem expense_nonneg (h : Supported ρ π) (v : B → Ω → A) (i : B) (a : A) :
    0 ≤ expense v ρ π i a := by
  have hh : Supported ρ (updated v ρ π i) := h.refresh_right _
  refine sum_nonneg fun x _ => ?_
  rcases (hh.right x).eq_or_lt with hz | hp
  · have h0 : ρ x = 0 := le_antisymm
      (not_lt.mp fun hx => (hh.support x hx).ne hz) (hh.left x)
    simp [← hz,h0,cost]
  · exact (sq_nonneg _).trans (hell_le (hh.left x) hp)

variable [Fintype A]

theorem expense_sum (h : Supported ρ π) (v : B → Ω → A) (i : B) :
    (∑ a, expense v ρ π i a) = residual v ρ π {i} := by
  let e := outside v {i}
  have he : ∑ x, updated v ρ π i x = ∑ x, ρ x := by
    rw [← marginal_sum e, ← marginal_sum e ρ]
    exact congrArg (fun t => ∑ z, t z) (marginal_refresh h e)
  unfold expense
  rw [sum_fiberwise]
  simp only [cost,sum_add_distrib,sum_sub_distrib,he,sub_add_cancel]
  rfl

/-- Erasing pins can be done deterministically on an exterior assignment. -/
theorem retained_marginal (h : Supported ρ π) (v : B → Ω → A)
    {U : Finset B} {i : B} (hi : i ∈ U) :
    marginal (outside v U) ρ = marginal (outside v U) (updated v ρ π i) := by
  let k : (B → Option A) → B → Option A := fun z j => if j ∈ U then none else z j
  have he : k ∘ outside v {i} = outside v U := by
    funext x j
    by_cases hj : j = i <;> simp [k, outside, hj, hi]
  rw [← he, ← marginal_comp, ← marginal_comp, updated, marginal_refresh h]

/-- Data processing for a single symbol under the given initial pins. -/
theorem expense_bound (h : Supported ρ π) (v : B → Ω → A)
    {U : Finset B} {i : B} (hi : i ∈ U) (a : A) :
    (∑ x, ρ x * cost (prob v ρ U i x a) (prob v (updated v ρ π i) U i x a)) ≤
      expense v ρ π i a := by
  let φ : (B → Option A) → ℝ := fun z =>
    cost (marginal (v i) (given (outside v U) ρ z) a)
         (marginal (v i) (given (outside v U) (updated v ρ π i) z) a)
  change (∑ x, ρ x * φ (outside v U x)) ≤ _
  rw [← marginal_test]
  exact Symbol.data_processing (h.refresh_right _) _ (v i) (retained_marginal h v hi) a

/-- The squared Hellinger cost before a site update is dominated by twice
its local expense plus twice the response to the update. -/
theorem gap_step (h : Supported ρ π) (v : B → Ω → A)
    {U : Finset B} {i : B} (hi : i ∈ U) (a : A) :
    (∑ x, ρ x * gap v ρ π U i x a) ≤ 2 * expense v ρ π i a + 2 * response v ρ π U i a := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (expense_bound h v hi a)
    (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
  rw [response, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hp : Supported (prob v ρ U i x) (prob v (updated v ρ π i) U i x) :=
    p_support (h.refresh_right _) v U i x
  have hsup (hz : prob v (updated v ρ π i) U i x a = 0) : prob v ρ U i x a = 0 :=
    le_antisymm (not_lt.mp fun hu => (hp.support a hu).ne' hz) (hp.left a)
  rw [mul_left_comm (2 : ℝ) (ρ x), mul_left_comm (2 : ℝ) (ρ x), ← mul_add]
  exact mul_le_mul_of_nonneg_left (two_steps (hp.left a) (hp.right a) hsup) (h.left x)

/-- Full conditional amplification implies the same domination for the
conditional output marginal of the updated law on any feasible fibre. -/
theorem updated_amp (h : Supported ρ π) (v : B → Ω → A)
    {U : Finset B} {i : B} (hi : i ∈ U) {K : ℝ}
    (amp : ∀ x, 0 < π x → ∀ a, prob v π {i} i x a ≤ K * prob v π U i x a)
    (x : Ω) (hx : 0 < ρ x) (a : A) :
    prob v (updated v ρ π i) U i x a ≤ K * prob v π U i x a := by
  let f := outside v U
  have hp := hx.trans_le (below f h.left x)
  have hz := (h.given f (f x)).left
  rw [updated,refresh_prob h v U i hi]
  calc
    _ ≤ ∑ y, given f ρ (f x) y * (K * prob v π U i x a) := by
      refine sum_le_sum fun y _ => ?_
      rcases (hz y).eq_or_lt with hy|hy
      · change given f ρ (f x) y * _ ≤ _
        rw [← hy,zero_mul,zero_mul]
      obtain ⟨he,hρ⟩ := given_positive f h.left hy
      have ht := amp y (h.support y hρ) a
      have hs : prob v π U i y a = prob v π U i x a := by
        unfold prob
        rw [show outside v U y = outside v U x from he]
      rw [hs] at ht
      exact mul_le_mul_of_nonneg_left ht hy.le
    _ = _ := by rw [← sum_mul, given_sum f ρ hp, one_mul]

/-- The scalar comparison, before summing over the output symbols. -/
theorem scalar_symbol (h : Supported ρ π) (v : B → Ω → A)
    {U : Finset B} {i : B} (hi : i ∈ U) {s K : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (amp : ∀ x, 0 < π x → ∀ a, prob v π {i} i x a ≤ K * prob v π U i x a) (a : A) :
    (∑ x, ρ x * cost (prob v ρ U i x a) (prob v π U i x a)) ≤
      (1+1/s) * expense v ρ π i a + factor s K * response v ρ π U i a := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (expense_bound h v hi a)
    (by positivity : 0 ≤ 1 + 1/s)) le_rfl)
  rw [response, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm _ (ρ x), mul_left_comm (factor s K) (ρ x), ← mul_add]
  rcases (h.left x).eq_or_lt with hx|hx
  · rw [← hx, zero_mul, zero_mul]
  have hp : Supported (prob v ρ U i x) (prob v (updated v ρ π i) U i x) :=
    p_support (h.refresh_right _) v U i x
  have hsup (hz : prob v (updated v ρ π i) U i x a = 0) : prob v ρ U i x a = 0 :=
    le_antisymm (not_lt.mp fun hu => (hp.support a hu).ne' hz) (hp.left a)
  exact mul_le_mul_of_nonneg_left (scalar hs hK (hp.left a) (hp.right a)
    ((p_support h v U i x).right a) (updated_amp h v hi amp x hx a) hsup) hx.le

/-- Sum the symbol costs to recover the KL chain-rule increment. The
equal-mass cancellation is needed only on positive competitor fibres. -/
theorem cost_drop (h : Supported ρ π) (v : B → Ω → A) (U : Finset B) (i : B) :
    residual v ρ π U - residual v ρ π (U.erase i) =
      ∑ a, ∑ x, ρ x * cost (prob v ρ U i x a) (prob v π U i x a) := by
  let f := outside v U
  let H := fun z => kl (marginal (v i) (given f ρ z)) (marginal (v i) (given f π z))
  rw [residual_drop h v U i, marginal_test f ρ H, sum_comm (s := univ) (t := univ)
    (f := fun a x => ρ x * cost (prob v ρ U i x a) (prob v π U i x a))]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  rcases (h.left x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  have hm := hx.trans_le (below f h.left x)
  have hp := (h.map f).support _ hm
  have hρ : ∑ a, prob v ρ U i x a = 1 := (marginal_sum _ _).trans (given_sum f ρ hm)
  have hπ : ∑ a, prob v π U i x a = 1 := (marginal_sum _ _).trans (given_sum f π hp)
  simp only [cost,sum_add_distrib,sum_sub_distrib,hρ,hπ,sub_add_cancel]
  rfl

theorem scalar_step (h : Supported ρ π) (v : B → Ω → A)
    {U : Finset B} {i : B} (hi : i ∈ U) {s K : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (amp : ∀ x, 0 < π x → ∀ a, prob v π {i} i x a ≤ K * prob v π U i x a) :
    residual v ρ π U - residual v ρ π (U.erase i) ≤
      (1+1/s) * residual v ρ π {i} + factor s K * ∑ a, response v ρ π U i a := by
  rw [cost_drop h, ← expense_sum h v i, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun a _ => scalar_symbol h v hi hs hK amp a

end Block
