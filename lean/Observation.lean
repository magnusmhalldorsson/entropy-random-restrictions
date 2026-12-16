import Reveal
import Symbol

/-! Observations and conditional expectations for a fixed collection of blocks.
In this development U is the set of blocks that remain free. -/
noncomputable section
namespace Block
open EntropyBridge Finset Reveal LocalComparison

variable {Ω I J A B : Type*} [Fintype Ω] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [Fintype B] [DecidableEq B]
  {ρ π : Ω → ℝ}

omit [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem coarser (f : Ω → I) (g : Ω → J) (h : ∀ x y, g x = g y → f x = f y)
    (x : Ω) : ∃ k : J → I, k ∘ g = f := by
  classical
  let k (z : J) := if e : ∃ y, g y = z then f e.choose else f x
  refine ⟨k, funext fun y => ?_⟩
  have e : ∃ w, g w = g y := ⟨y, rfl⟩
  simp only [Function.comp_apply, k, dif_pos e]
  exact h _ _ e.choose_spec

omit [Fintype I] [Fintype J] in
theorem same_given (f : Ω → I) (g : Ω → J) (π : Ω → ℝ) (x : Ω)
    (h : ∀ z, f z = f x ↔ g z = g x) :
    given f π (f x) = given g π (g x) := by
  funext y
  simp only [given, marginal, h]

omit [Fintype I] in
theorem below (f : Ω → I) (h : ∀ x, 0 ≤ ρ x) (x : Ω) :
    ρ x ≤ marginal f ρ (f x) :=
  single_le_sum (fun z _ => h z) (mem_filter.mpr ⟨mem_univ _, rfl⟩)

omit [Fintype I] in
theorem given_positive (f : Ω → I) (h : ∀ x, 0 ≤ ρ x) {x : Ω} {y : I}
    (ht : 0 < given f ρ y x) : f x = y ∧ 0 < ρ x := by
  by_cases e : f x = y
  · refine ⟨e, ?_⟩
    rcases (h x).eq_or_lt with h0 | hp
    · simp [given, ← h0] at ht
    · exact hp
  · simp [given, e] at ht

omit [Fintype I] [Fintype J] in
theorem nested (f : Ω → I) (g : Ω → J) (h : ∀ x y, g x = g y → f x = f y)
    (hn : ∀ x, 0 ≤ ρ x) {x : Ω} {y : I} (ht : 0 < given f ρ y x) :
    given g (given f ρ y) (g x) = given g ρ (g x) := by
  obtain ⟨he,hp⟩ := given_positive f hn ht
  subst y
  have hmass : marginal g (given f ρ (f x)) (g x) =
      marginal g ρ (g x) / marginal f ρ (f x) := by
    rw [marginal_given]
    congr 1
    have eq : (univ.filter fun z => (f z,g z) = (f x,g x)) =
        univ.filter (fun z => g z = g x) := by
      ext z
      simp [and_iff_right_of_imp (h z x)]
    unfold marginal
    rw [eq]
  funext z
  by_cases hz : g z = g x
  · rw [given, if_pos hz, hmass, given, if_pos (h z x hz), given, if_pos hz,
      div_div_div_cancel_right₀ (hp.trans_le (below f hn x)).ne']
  · simp [given, hz]

omit [Fintype I] in
theorem predict_symbol (f : Ω → I) (g : Ω → A) (π : Ω → ℝ) (a : A) (y : I) :
    predict π (fun x => if g x = a then 1 else 0) f y =
      marginal g (given f π y) a := by
  simp [predict, marginal, sum_filter]

/-- Average any test after first conditioning on the observed exterior.
No normalization of the initial weights is needed. -/
theorem average (f : Ω → I) (h : ∀ x, 0 ≤ ρ x) (H : Ω → ℝ) :
    ∑ y, marginal f ρ y * (∑ x, given f ρ y x * H x) = ∑ x, ρ x * H x := by
  change ∑ y, marginal f ρ y * predict ρ H f y = _
  simp_rw [fibre_average h]
  exact sum_fiberwise _ f _

omit [Fintype I] in
theorem refine_mass (h : Supported ρ π) (f : Ω → I) (e : Ω → J)
    (k : J → I) (hk : k ∘ e = f) (y : I) :
    marginal e (given f (refresh e ρ π) y) = marginal e (given f ρ y) := by
  subst f
  funext z
  rw [marginal_given, marginal_given, ← marginal_comp e k, ← marginal_comp e k ρ,
    marginal_refresh h e]
  let L : J → I × J := fun w => (k w,w)
  change marginal (L ∘ e) (refresh e ρ π) (y,z) / _ = marginal (L ∘ e) ρ (y,z) / _
  rw [← marginal_comp, ← marginal_comp e L ρ, marginal_refresh h e]

omit [Fintype I] in
theorem refresh_prediction (h : Supported ρ π) (f : Ω → I) (e : Ω → J)
    (k : J → I) (hk : k ∘ e = f) (H : Ω → ℝ) (y : I) :
    (∑ x, given f (refresh e ρ π) y x * H x) =
    ∑ x, given f ρ y x * predict π H e (e x) := by
  rw [← marginal_test e (given f ρ y) (predict π H e), ← refine_mass h f e k hk y]
  subst f
  rw [← sum_fiberwise univ e (fun x => given (k ∘ e) (refresh e ρ π) y x * H x)]
  apply sum_congr rfl
  intro z _
  rw [marginal_given, ← marginal_comp, marginal_refresh h e]
  let L : J → I × J := fun w => (k w,w)
  have eq : marginal (fun x => ((k ∘ e) x,e x)) (refresh e ρ π) (y,z) =
      if k z = y then marginal e ρ z else 0 := by
    change marginal (L ∘ e) _ _ = _
    rw [← marginal_comp, marginal_refresh h e]
    unfold marginal
    rw [sum_filter]
    simp only [L, Prod.mk.injEq]
    rw [sum_eq_single z]
    · split <;> simp_all only [and_true, if_true, if_false]
    · intro i _ hi
      simp [hi]
    · simp
  rw [eq, marginal_comp]
  by_cases hz : k z = y
  · rw [if_pos hz, predict]
    have hy : marginal (k ∘ e) (refresh e ρ π) y = marginal (k ∘ e) ρ y := by
      rw [← marginal_comp, marginal_refresh h e, marginal_comp]
    have ht : (∑ x, given e π z x * H x) = ∑ x with e x = z, π x / marginal e π z * H x := by
      simp [given, sum_filter]
    rw [ht, mul_sum]
    apply sum_congr rfl
    intro x hx
    have hx' := (mem_filter.mp hx).2
    rw [given, if_pos (show (k ∘ e) x = y by simp [hx',hz]), hy, refresh, hx']
    ring
  · rw [if_neg hz, zero_div, zero_mul]
    apply sum_eq_zero
    intro x hx
    simp [given, (mem_filter.mp hx).2, hz]

/-- The conditional marginal at a block under the pins outside U. -/
def prob (v : B → Ω → A) (r : Ω → ℝ) (U : Finset B) (i : B) (x : Ω) (a : A) :=
  marginal (v i) (given (outside v U) r (outside v U x)) a

def after (v : B → Ω → A) (r : Ω → ℝ) (U : Finset B) (i j : B)
    (x : Ω) (a b : A) :=
  marginal (v i) (given (fun y => (outside v U y, v j y)) r (outside v U x,b)) a

omit [Fintype Ω] [Fintype B] [DecidableEq A] in
theorem agree (v : B → Ω → A) (U : Finset B) (x y : Ω) :
    outside v U x = outside v U y ↔ ∀ k, k ∉ U → v k x = v k y := by
  constructor
  · intro h k hk
    simpa [outside, hk] using congrFun h k
  · intro h
    funext k
    by_cases hk : k ∈ U <;> simp [outside, hk, h]

omit [Fintype Ω] [Fintype B] [DecidableEq A] in
theorem refine_obs (v : B → Ω → A) {U L : Finset B} (h : L ⊆ U)
    (x y : Ω) (hxy : outside v L x = outside v L y) :
    outside v U x = outside v U y :=
  (agree v U x y).mpr fun k hk => (agree v L x y).mp hxy k (fun he => hk (h he))

theorem after_obs (v : B → Ω → A) (r : Ω → ℝ) (U : Finset B) (i j : B)
    (x : Ω) (a : A) :
    prob v r (U.erase j) i x a = after v r U i j x a (v j x) := by
  unfold prob after
  rw [same_given (outside v (U.erase j)) (fun y => (outside v U y, v j y)) r x]
  intro z
  simp only [Prod.mk.injEq, agree, mem_erase]
  constructor
  · intro h
    exact ⟨fun k hk => h k (fun hh => hk hh.2), h j (fun hh => hh.1 rfl)⟩
  · rintro ⟨h,hj⟩ k hk
    by_cases he : k = j
    · exact he.symm ▸ hj
    · exact h k fun hh => hk ⟨he, hh⟩

omit [Fintype I] in
theorem weighted_const (f : Ω → I) (h : ∀ x, 0 ≤ ρ x) {y : I}
    (hp : 0 < marginal f ρ y) (H : Ω → ℝ) (c : ℝ)
    (hc : ∀ x, 0 < given f ρ y x → H x = c) :
    (∑ x, given f ρ y x * H x) = c := by
  calc
    _ = ∑ x, given f ρ y x * c := by
      apply sum_congr rfl
      intro x _
      rcases ((Supported.given (ρ := ρ) (π := ρ) ⟨h,h,fun _ a => a⟩ f y).left x).eq_or_lt with hz | hx
      · simp [← hz]
      · rw [hc x hx]
    _ = c := by rw [← sum_mul, given_sum f ρ hp, one_mul]

variable [Fintype A]
theorem refresh_prob (h : Supported ρ π) (v : B → Ω → A) (U : Finset B) (i : B)
    (hi : i ∈ U) (x : Ω) (a : A) :
    prob v (refresh (outside v {i}) ρ π) U i x a =
      ∑ z, given (outside v U) ρ (outside v U x) z * prob v π {i} i z a := by
  obtain ⟨k,hk⟩ := coarser _ _ (refine_obs v (singleton_subset_iff.mpr hi)) x
  have hh := refresh_prediction h _ _ k hk (fun z => if v i z = a then 1 else 0) (outside v U x)
  simp_rw [predict_symbol] at hh
  simpa only [prob, marginal, sum_filter, mul_ite, mul_one, mul_zero] using hh

end Block
