import RewardRange
/-! Pair a reveal order with its reverse. A non-self label is active in
only one of the two comparisons. There is no random order to integrate. -/
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block LocalComparison CliqueBounds.Bounds
section
variable {Ω B A : Type*} [Fintype Ω] [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  {ρ π : Ω → ℝ}
theorem one_amp (h : Supported ρ π) (v : B → Ω → A)
    {U : Finset B} {i : B} (hi : i ∈ U) {K : ℝ}
    (a : A) (amp : ∀ x, 0 < π x → prob v π {i} i x a ≤ K * prob v π U i x a)
    (x : Ω) (hx : 0 < ρ x) :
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
      have ht := amp y (h.support y hρ)
      have hs : prob v π U i y a = prob v π U i x a := by
        unfold prob
        rw [show outside v U y = outside v U x from he]
      rw [hs] at ht
      exact mul_le_mul_of_nonneg_left ht hy.le
    _ = _ := by rw [← sum_mul, given_sum f ρ hp, one_mul]

/-- The scalar comparison, before summing over the output symbols. -/
theorem one_symbol (h : Supported ρ π) (v : B → Ω → A)
    {U : Finset B} {i : B} (hi : i ∈ U) {s K : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (a : A) (amp : ∀ x, 0 < π x → prob v π {i} i x a ≤ K * prob v π U i x a) :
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
    ((p_support h v U i x).right a) (one_amp h v hi a amp x hx) hsup) hx.le

end
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {S U : Finset V} {i a : V} {R s t : ℝ} {ρ ν : (V → V) → ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "α" => (R/N)
variable (h : Small V R) (hp : Global.Pin v (law V R) S ν) (hs : 0 < s) (ht : 0 < t)
    (hr : Supported ρ ν)
include h hp
theorem quiet (hi : i ∈ U) (ha : a ∉ U.erase i) (x : V → V) (hx : 0 < ν x) :
    prob v ν {i} i x a ≤ 4 * prob v ν U i x a := by
  by_cases his : i ∈ S
  · rw [prob_inter (nn R) hp hx,prob_inter (nn R) hp hx,inter_eq_left.mpr (singleton_subset_iff.mpr his)]
    exact option_le h (mem_singleton_self _) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hi,his⟩))
      (by simp) a (fun e he => False.elim (ha (mem_erase.mpr ⟨fun z => he (mem_singleton.mpr z),
        (mem_inter.mp e).1⟩)))
  · rw [frozen (nn R) hp hx his,frozen (nn R) hp hx his]; split <;> norm_num

def error (s t R : ℝ) := factor s (2*R) + factor t 4
def coeff (s t : ℝ) := 1+1/(2*s)+1/t

include hs ht hr
theorem single (hi : i ∈ U) (a : V) :
    ∑ x, ρ x * cost (prob v ρ U i x a) (prob v ν U i x a) ≤
    (1+1/t+(if a ∈ U.erase i then 1/s else 0))*expense v ρ ν i a +
      error s t R * response v ρ ν U i a := by
  have hr' := pos h
  have he := expense_nonneg hr v i a
  have hz : 0 ≤ response v ρ ν U i a := sum_nonneg fun x _ => mul_nonneg (hr.left x) (sq_nonneg _)
  have hs' : 0 ≤ factor s (2*R) := by unfold factor; positivity
  have ht' : 0 ≤ factor t 4 := by unfold factor; positivity
  split
  · refine (one_symbol hr v hi hs (show 1 ≤ 2*R by linarith [h.one]) a
      (fun x hx => (test h hp hs).amp U i hi x hx a)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [one_div_pos.mpr ht]) he)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht') hz)
  · next ha =>
    refine (one_symbol hr v hi ht (show (1:ℝ) ≤ 4 by norm_num) a (quiet h hp hi ha)).trans ?_
    rw [add_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs') hz)

theorem paired (U : Finset V) (hi : i ∉ U) :
    (residual v ρ ν (insert i U) - residual v ρ ν U) +
      (residual v ρ ν Uᶜ - residual v ρ ν (insert i U)ᶜ) ≤
    2*(coeff s t * residual v ρ ν {i} +
      error s t R * ∑ c, (test h hp hs).U₀ i c * worst (cells S) v ρ ν c) := by
  have hi' : i ∈ Uᶜ := mem_compl.mpr hi
  have hi'' := mem_insert_self i U
  have e : (insert i U)ᶜ = Uᶜ.erase i := by ext; simp
  have ht1 := (test h hp hs).full_response hr hi''
  have ht2 := (test h hp hs).full_response hr hi'
  have hr' := pos h
  have he : 0 ≤ error s t R := by unfold error factor; positivity
  have r1 := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) he
  have r2 : residual v ρ ν (insert i U) - residual v ρ ν U =
      ∑ a, ∑ x, ρ x * cost (prob v ρ (insert i U) i x a) (prob v ν (insert i U) i x a) := by
    simpa only [erase_insert hi] using cost_drop hr v (insert i U) i
  rw [e,r2,cost_drop hr v Uᶜ i,← sum_add_distrib]
  refine (sum_le_sum fun a _ => add_le_add (single h hp hs ht hr hi'' a)
    (single h hp hs ht hr hi' a)).trans ?_
  have hb (a : V) : (1+1/t+(if a ∈ (insert i U).erase i then 1/s else 0))*expense v ρ ν i a +
      (1+1/t+(if a ∈ Uᶜ.erase i then 1/s else 0))*expense v ρ ν i a ≤
      2*coeff s t*expense v ρ ν i a := by
    rw [← add_mul,erase_insert hi]
    apply mul_le_mul_of_nonneg_right _ (expense_nonneg hr v i a)
    unfold coeff
    simp only [mem_erase,mem_compl]
    by_cases hu : a ∈ U
    · simp only [hu,not_true_eq_false,and_false,if_false,if_true]; exact le_of_eq (by ring)
    · simp only [hu,not_false_eq_true,and_true,if_false]
      split
      · exact le_of_eq (by ring)
      · rw [show 2*(1+1/(2*s)+1/t) = 2*(1+1/t)+1/s by ring]
        linarith [one_div_pos.mpr hs]
  have hz := sum_le_sum (s:=univ) fun a _ => hb a
  simp only [sum_add_distrib,← mul_sum,expense_sum hr] at hz ⊢
  linarith only [hz,r1]
omit hr in
theorem two_orders : Global.AT v S ν (coeff s t + 352*α * error s t R) := by
  intro ρ hρ hn
  let T := test h hp hs
  let w := worst (cells S) v ρ ν
  let d (i : V) := 2*(coeff s t * residual v ρ ν {i} +
      error s t R * ∑ c, T.U₀ i c * w c)
  let r := residual v ρ ν
  have aux (U : Finset V) :
      r U - r ∅ + (r univ - r Uᶜ) ≤ ∑ i ∈ U, d i := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih =>
      rw [sum_insert hi]
      have step : (r (insert i U) - r U) + (r Uᶜ - r (insert i U)ᶜ) ≤ d i :=
        paired h hp hs ht hρ U hi
      linarith only [ih,step]
  have total := aux univ
  simp only [r,compl_univ,empty_residual hρ v (fun _ _ _ _ e => funext e),
    residual_full hρ v (hn.trans (Global.pin_norm hp).symm),sub_zero,
    d,← mul_sum,sum_add_distrib] at total
  have ha := apos h
  have hr' := pos h
  have he : 0 ≤ error s t R := by unfold error factor; positivity
  have hm := (col_mass T.U₀ w (colU h hp hs) (worst_nonneg _ _ _ _)).trans
    (mul_le_mul_of_nonneg_left (T.worst_sum hρ (colT h hp hs) (by linarith [h.tiny])) (by positivity))
  have hd : 1/2 ≤ 1-2*(64*α) := by linarith [h.tiny]
  have hw := hm.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Global.cost_nonneg hρ v univ))
      (by norm_num) hd) (by positivity))
  rw [pin_cost hp hρ (fun _ _ e => funext e)]
  have eh := mul_le_mul_of_nonneg_left hw he
  unfold Global.cost at eh ⊢
  linarith only [total,eh]
end Clique.Range
