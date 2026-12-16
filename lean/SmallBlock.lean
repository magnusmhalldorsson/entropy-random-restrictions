import Mixing
import LocalComparison

/-!
# Uniform entropy comparison for a fixed number of sites

The conditional laws stay on the original finite state space, with zero
weights outside each fibre. The variance induction is specialised to the
square root of the density. Its variance is one minus the squared affinity.
-/

noncomputable section
namespace SmallBlock
open EntropyBridge Finset Real

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X]
  {μ ρ : Ω → ℝ} {v : ι → Ω → X} {S : Finset ι} {K r : ℝ}

/-- An equivalent quadratic form of the pair correlation bound. It suffices
to test the upper sign since one function may be replaced by its negative. -/
def Pair (μ : Ω → ℝ) (u v : Ω → X) (r : ℝ) : Prop :=
  ∀ f g : X → ℝ,
    2 * ((∑ x, μ x * (f (u x) * g (v x))) -
      (∑ x, μ x * f (u x)) * (∑ x, μ x * g (v x))) ≤
    r * (((∑ x, μ x * (f (u x))^2) - (∑ x, μ x * f (u x))^2) +
          ((∑ x, μ x * (g (v x))^2) - (∑ x, μ x * g (v x))^2))

/-- The two tests concern only the reference law. The induction descends
through all feasible pinnings of a free site. -/
inductive Good (v : ι → Ω → X) (K r : ℝ) : Finset ι → (Ω → ℝ) → Prop where
  | intro (S : Finset ι) (μ : Ω → ℝ)
      (fixed : ∀ x y, 0 < μ x → 0 < μ y → outside v S x = outside v S y)
      (amplify : ∀ i ∈ S, ∀ a z,
        marginal (v i) (given (outside v {i}) μ z) a ≤ K * marginal (v i) μ a)
      (pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Pair μ (v i) (v j) r)
      (child : ∀ i ∈ S, ∀ a, 0 < marginal (v i) μ a →
        Good v K r (S.erase i) (given (v i) μ a)) : Good v K r S μ

def affinity (ρ μ : Ω → ℝ) := ∑ x, √(ρ x) * √(μ x)

def gain (ρ μ : Ω → ℝ) (f : Ω → X) (a : X) :=
  (∑ x with f x = a, √(ρ x) * √(μ x)) / marginal f μ a

/-- Cauchy-Schwarz with its exact affinity-dependent factors. -/
theorem tv_le (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1) :
    Mixing.tv ρ μ ^ 2 ≤ 1 - affinity ρ μ ^ 2 := by
  let u := fun x => |√(ρ x) - √(μ x)|
  let w := fun x => √(ρ x) + √(μ x)
  have hu : (∑ x, u x ^ 2) = 2 - 2 * affinity ρ μ := by
    simp only [u, sq_abs, sub_sq, Real.sq_sqrt (h.left _), Real.sq_sqrt (h.right _),
      mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, hρ, hμ, affinity]
    ring
  have hw : (∑ x, w x ^ 2) = 2 + 2 * affinity ρ μ := by
    simp only [w, add_sq, Real.sq_sqrt (h.left _), Real.sq_sqrt (h.right _),
      mul_assoc, sum_add_distrib, ← mul_sum, hρ, hμ, affinity]
    ring
  have hid (x : Ω) : |ρ x - μ x| = u x * w x := by
    have hwx : 0 ≤ w x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg hwx]
    unfold u w
    rw [← abs_mul, mul_comm (_ - _) (_ + _), ← sq_sub_sq, Real.sq_sqrt (h.left x), Real.sq_sqrt (h.right x)]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq univ u w
  rw [hu, hw] at hs
  unfold Mixing.tv
  simp_rw [hid]
  linarith only [hs]

theorem affinity_kl (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1) :
    1 - affinity ρ μ ^ 2 ≤ kl ρ μ := by
  have h1 : 2 - 2 * affinity ρ μ = ∑ x, LocalComparison.hell (ρ x) (μ x) := by
    simp only [LocalComparison.hell, sub_sq, Real.sq_sqrt (h.left _), Real.sq_sqrt (h.right _),
      mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, hρ, hμ, affinity]
    ring
  have h2 : (∑ x, LocalComparison.hell (ρ x) (μ x)) ≤
      ∑ x, LocalComparison.cost (ρ x) (μ x) := by
    apply sum_le_sum
    intro x _
    rcases (h.right x).eq_or_lt with hx | hx
    · have hz : ρ x = 0 := le_antisymm
        (not_lt.mp fun hpos => (h.support x hpos).ne hx) (h.left x)
      simp [LocalComparison.hell, LocalComparison.cost, ← hx, hz]
    · exact LocalComparison.hell_le (h.left x) hx
  have h3 : (∑ x, LocalComparison.cost (ρ x) (μ x)) = kl ρ μ := by
    simp only [LocalComparison.cost, kl, sum_add_distrib, sum_sub_distrib, hρ, hμ, sub_add_cancel]
  linarith only [h1, h2, h3, sq_nonneg (1 - affinity ρ μ)]

omit [Fintype X] in
theorem zero_fibre (h : Supported ρ μ) (f : Ω → X) (a : X)
    (hz : marginal f ρ a = 0) : (∑ x with f x = a, √(ρ x) * √(μ x)) = 0 := by
  refine sum_eq_zero fun x hx => ?_
  have hzero : ρ x = 0 := le_antisymm ((single_le_sum (fun y _ => h.left y) hx).trans_eq hz)
    (h.left x)
  simp [hzero]

theorem gain_test (h : Supported ρ μ) (f : Ω → X) (g : X → ℝ) :
    (∑ x, √(ρ x) * √(μ x) * g (f x)) =
      ∑ x, μ x * (gain ρ μ f (f x) * g (f x)) := by
  rw [← marginal_test f μ (fun a => gain ρ μ f a * g a),
    ← sum_fiberwise univ f (fun x => √(ρ x) * √(μ x) * g (f x))]
  apply sum_congr rfl
  intro a _
  have ha : marginal f μ a * gain ρ μ f a = ∑ x with f x = a, √(ρ x) * √(μ x) := by
    rcases ((h.map f).left a).eq_or_lt with h0 | hp
    · simp [gain, zero_fibre h f a h0.symm]
    · exact mul_div_cancel₀ _ ((h.map f).support a hp).ne'
  rw [← mul_assoc, ha, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem gain_expect (h : Supported ρ μ) (f : Ω → X) :
    (∑ x, μ x * gain ρ μ f (f x)) = affinity ρ μ := by
  simpa only [mul_one, affinity] using (gain_test h f (fun _ => 1)).symm

def second (ρ μ : Ω → ℝ) (f : Ω → X) :=
  ∑ x, μ x * gain ρ μ f (f x)^2

theorem gain_square (h : Supported ρ μ) (f : Ω → X) :
    (∑ x, √(ρ x) * √(μ x) * gain ρ μ f (f x)) = second ρ μ f := by
  simpa only [second, sq] using gain_test h f (gain ρ μ f)

/-- The variance remaining after observing f is averaged with the competitor's
marginal. This change of weights is important for the entropy induction. -/
theorem gain_remaining (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (f : Ω → X) :
    1 - second ρ μ f =
      ∑ a, marginal f ρ a * (1 - affinity (given f ρ a) (given f μ a)^2) := by
  simp only [mul_sub, mul_one, sum_sub_distrib, marginal_sum, hρ]
  congr 1
  unfold second
  rw [← marginal_test f μ (fun a => gain ρ μ f a ^ 2)]
  refine sum_congr rfl fun a _ => ?_
  rcases ((h.map f).left a).eq_or_lt with h0 | hr
  · simp [gain, zero_fibre h f a h0.symm, ← h0]
  have hp := (h.map f).support a hr
  have hg : affinity (given f ρ a) (given f μ a) =
      (∑ x with f x = a, √(ρ x) * √(μ x)) / (√(marginal f ρ a) * √(marginal f μ a)) := by
    rw [affinity, sum_filter, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : f x = a
    · rw [given, given, if_pos hx, if_pos hx, if_pos hx, Real.sqrt_div (h.left x),
        Real.sqrt_div (h.right x), div_mul_div_comm, div_eq_mul_inv]
    · simp [given, hx]
  rw [hg, div_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hp.le, gain]
  field_simp

/- Expanded square after scaling the square root density by (1+r).
Only first and second moments of the two conditional expectations occur. -/
private theorem point_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p u f g : ℝ) :
    0 ≤ p^2 * a + u^2 * b + b * f^2 + b * g^2 + 2 * (b * (f * g)) -
      2 * u * (b * f) - 2 * u * (b * g) + 2 * p * u * (√a * √b) -
      2 * p * (√a * √b * f) - 2 * p * (√a * √b * g) := by
  linarith only [sq_nonneg (p * √a + √b * (u - f - g)),
    congrArg (fun t : ℝ => p^2 * t) (Real.sq_sqrt ha),
    congrArg (fun t : ℝ => (u-f-g)^2 * t) (Real.sq_sqrt hb)]

/-- Two different pins together retain at least (1-r) times the initial
variance. The tested functions are conditional expectations of √(ρ/μ). -/
theorem pair_remaining (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (u w : Ω → X) (hp : Pair μ u w r) (hr : 0 ≤ r) :
    (1-r) * (1-affinity ρ μ ^ 2) ≤ (1-second ρ μ u) + (1-second ρ μ w) := by
  let t := (1-r)*affinity ρ μ
  have hs := Finset.sum_nonneg (s := univ) (fun x _ =>
    point_square (h.left x) (h.right x) (1+r) t (gain ρ μ u (u x)) (gain ρ μ w (w x)))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hρ, hμ, gain_expect h,
    gain_square h, mul_one] at hs
  have he := hp (gain ρ μ u) (gain ρ μ w)
  rw [gain_expect h u, gain_expect h w] at he
  apply (mul_le_mul_iff_right₀ (show 0 < 1+r by linarith)).mp
  unfold second affinity
  unfold second affinity t at hs
  simp only [affinity] at he hs
  linarith only [hs, he]

theorem cost_nonneg (h : Supported ρ μ) (v : ι → Ω → X) (i : ι) :
    0 ≤ residual v ρ μ {i} := by
  unfold EntropyBridge.residual
  apply kl_nonneg (h.refresh_right _)
  rw [← marginal_sum (outside v {i}) ρ, ← marginal_sum (outside v {i}) (refresh _ _ _),
    marginal_refresh h]

/-- Pinning a different site and averaging preserves a site's expected
conditional divergence. The calculation is valid even for null fibres. -/
theorem average_site (h : Supported ρ μ) (v : ι → Ω → X) (i j : ι) (hne : j ≠ i) :
    (∑ a, marginal (v i) ρ a *
      residual v (given (v i) ρ a) (given (v i) μ a) {j}) = residual v ρ μ {j} := by
  let f := v i
  let g := outside v {j}
  have he : ∀ x y, g x = g y ↔ (f x, g x) = (f y, g y) := by
    intro x y
    rw [Prod.mk.injEq]
    exact ⟨fun e => ⟨by simpa [g, f, outside, Ne.symm hne] using congrFun e i, e⟩, And.right⟩
  have h1 := kl_chain h g
  rw [kl_same_fibres h _ _ he, kl_refine h f g] at h1
  have h2 := kl_chain h f
  rw [kl_conditional h] at h2
  have h3 := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun a _ => congrArg (fun z => marginal f ρ a * z) (kl_chain (h.given f a) g))
  simp only [mul_add, sum_add_distrib] at h3
  change (∑ a, marginal f ρ a *
      kl (given f ρ a) (refresh g (given f ρ a) (given f μ a))) = kl ρ (refresh g ρ μ)
  linarith only [h1,h2,h3]

theorem average_costs (h : Supported ρ μ) (v : ι → Ω → X) (S : Finset ι) (i : ι) :
    (∑ a, marginal (v i) ρ a *
      ∑ j ∈ S.erase i, residual v (given (v i) ρ a) (given (v i) μ a) {j}) ≤
        ∑ j ∈ S, residual v ρ μ {j} := by
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i S)
    (fun j _ _ => cost_nonneg h v j))
  exact (sum_congr rfl (fun j hj => average_site h v i j (mem_erase.mp hj).1)).le

/-- An elementary device for the two inductions. A uniform conditional
bound by the remaining costs yields a bound by the original cost sum. -/
theorem average_bound (h : Supported ρ μ) (v : ι → Ω → X) (S : Finset ι) (i : ι)
    (F : (Ω → ℝ) → (Ω → ℝ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a, 0 < marginal (v i) ρ a →
      F (given (v i) ρ a) (given (v i) μ a) ≤ C *
        ∑ j ∈ S.erase i, residual v (given (v i) ρ a) (given (v i) μ a) {j}) :
    (∑ a, marginal (v i) ρ a * F (given (v i) ρ a) (given (v i) μ a)) ≤
      C * ∑ j ∈ S, residual v ρ μ {j} := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (average_costs h v S i) hC)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm C]
  rcases ((h.map (v i)).left a).eq_or_lt with hz | ha
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (hb a ha) ha.le

omit [Fintype X] [DecidableEq X] in
theorem marginal_full {I : Type*} [DecidableEq I] (f : Ω → I) (i : I)
    (hh : ∀ x, 0 ≤ ρ x) (hn : ∑ x, ρ x = 1) (hf : ∀ x, 0 < ρ x → f x = i) :
    marginal f ρ i = 1 := by
  rw [← hn, marginal]
  refine sum_subset (filter_subset _ _) fun x hx hne => ?_
  exact le_antisymm (not_lt.mp fun hp => hne (mem_filter.mpr ⟨hx,hf x hp⟩)) (hh x)

omit [Fintype X] in
/-- For a singleton free set the sole site cost is the entire divergence. -/
theorem singleton (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1) (i : ι)
    (fixed : ∀ x y, 0 < μ x → 0 < μ y → outside v {i} x = outside v {i} y) :
    kl ρ μ = ∑ j ∈ ({i} : Finset ι), residual v ρ μ {j} := by
  have hr : refresh (outside v {i}) ρ μ = μ := by
    funext x
    rcases (h.right x).eq_or_lt with hz | hp
    · simp [refresh, ← hz]
    rw [refresh, marginal_full _ _ h.left hρ (fun y hy => fixed y x (h.support y hy) hp),
      marginal_full _ _ h.right hμ (fun y hy => fixed y x hy hp)]
    simp
  rw [sum_singleton, EntropyBridge.residual, hr]

/-- Variance comparison for the square root density on a nonempty
free set. The exponent counts the number of nontrivial pinning steps. -/
theorem variance (test : Good v K r S μ) (hr : 0 ≤ r) (hr1 : r < 1)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (hpos : 0 < S.card) :
    1 - affinity ρ μ ^ 2 ≤ (2/(1-r))^(S.card - 1) * ∑ j ∈ S, residual v ρ μ {j} := by
  induction test generalizing ρ with
  | intro S μ fixed _ pairs _ ih =>
    by_cases h1 : S.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      rw [h1, Nat.sub_self, pow_zero, one_mul, ← singleton h hρ hμ i fixed]
      exact affinity_kl h hρ hμ
    have h2 : 1 < S.card := by omega
    have hrp : 0 < 1-r := by linarith
    let B := (2/(1-r))^(S.card - 2)
    have hb (i : ι) (hi : i ∈ S) :
        1 - second ρ μ (v i) ≤ B * ∑ j ∈ S, residual v ρ μ {j} := by
      rw [gain_remaining h hρ]
      refine average_bound h v S i (fun u w => 1-affinity u w ^ 2)
        (by unfold B; positivity) ?_
      intro a ha
      have hp := (h.map (v i)).support a ha
      have hh := ih i hi a hp (h.given _ a)
        (given_sum _ _ ha) (given_sum _ _ hp) (by rw [card_erase_of_mem hi]; omega)
      rw [card_erase_of_mem hi, Nat.sub_sub] at hh
      exact hh
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp h2
    have hstep := (pair_remaining h hρ hμ (v i) (v j) (pairs i hi j hj hne) hr).trans
      (add_le_add (hb i hi) (hb j hj))
    rw [show S.card-1 = S.card-2+1 by omega, pow_succ (2/(1-r)), mul_comm ((2/(1-r)) ^ _),
      mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hrp, mul_comm _ (1-r)]
    exact hstep.trans_eq (by unfold B; ring)

omit [Fintype X] in
/-- The marginal after refreshing the complement of f is an average of
conditional probabilities under the reference distribution. -/
theorem refresh_average {I : Type*} [Fintype I] [DecidableEq I]
    (f : Ω → I) (g : Ω → X) (a : X) (ρ μ : Ω → ℝ) :
    marginal g (refresh f ρ μ) a =
      ∑ x, ρ x * marginal g (given f μ (f x)) a := by
  rw [← marginal_test f ρ (fun z => marginal g (given f μ z) a), marginal,
    ← sum_fiberwise (univ.filter fun x => g x = a) f (refresh f ρ μ)]
  refine sum_congr rfl fun z _ => ?_
  rw [marginal_given, mul_div_assoc', mul_comm (marginal f ρ z), mul_div_assoc]
  unfold marginal
  rw [sum_mul]
  have hs : (univ.filter fun x => (f x, g x) = (z,a)) =
      ((univ.filter fun x => g x = a).filter fun x => f x = z) := by
    ext x
    simp [and_comm]
  rw [hs]
  refine sum_congr rfl fun x hx => ?_
  rw [refresh, (mem_filter.mp hx).2]
  rfl

theorem bounded_test (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (P : Ω → ℝ) {M : ℝ} (hl : ∀ x, 0 ≤ P x) (hu : ∀ x, P x ≤ M) :
    |(∑ x, ρ x * P x) - ∑ x, μ x * P x| ≤ M * Mixing.tv ρ μ := by
  have he : (∑ x, ρ x * P x) - ∑ x, μ x * P x =
      ∑ x, (ρ x - μ x) * (P x - M/2) := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, hρ, hμ]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Mixing.tv, show M * ((∑ x, |ρ x - μ x|) / 2) = (∑ x, |ρ x - μ x|) * (M/2) by ring, sum_mul]
  apply sum_le_sum
  intro x _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [hl x], by linarith [hu x]⟩

omit [Fintype X] in
theorem marginal_deviation {I : Type*} [Fintype I] [DecidableEq I]
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (f : Ω → I) (g : Ω → X)
    (hk : ∀ a z, marginal g (given f μ z) a ≤ K * marginal g μ a) (a : X) :
    |marginal g (refresh f ρ μ) a - marginal g μ a| ≤ K * marginal g μ a * Mixing.tv ρ μ := by
  have hid : refresh f μ μ = μ := by
    ext x
    rcases (h.right x).eq_or_lt with h0 | hp
    · simp [refresh, ← h0]
    have hh : 0 < marginal f μ (f x) := hp.trans_le (single_le_sum (fun y _ => h.right y)
      (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    rw [refresh, div_self hh.ne', mul_one]
  let P := fun x => marginal g (given f μ (f x)) a
  have hP : marginal g μ a = ∑ x, μ x * P x := by
    have he := refresh_average f g a μ μ
    rwa [hid] at he
  rw [refresh_average, hP]
  nth_rw 2 [← hP]
  exact bounded_test hρ hμ P (fun x => ((h.given f (f x)).map g).right a)
    (fun x => hk a (f x))

private theorem three_term {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hpq : 0 < p → 0 < q) (hqb : 0 < q → 0 < b) :
    p * log (p/b) ≤ 2 * (p * log (p/q)) + (q-b)^2 / b + 2*q - b - p := by
  rcases hb.eq_or_lt with hz | hb
  · have hq0 : q = 0 := le_antisymm (not_lt.mp fun hpos => (hqb hpos).ne hz) hq
    have hp0 : p = 0 := le_antisymm (not_lt.mp fun hpos => (hpq hpos).ne hq0.symm) hp
    simp [← hz, hq0, hp0]
  have hsq : (q-b)^2 / b + 2*q - b = q^2 / b := by field_simp; ring
  rw [add_assoc _ _ (2*q), add_sub_assoc, hsq]
  rcases hp.eq_or_lt with hz | hp
  · simpa [← hz] using (div_nonneg (sq_nonneg q) hb.le)
  have hq' := hpq hp
  have hh := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (div_pos (sq_pos_of_pos hq') hb) hp)) hp.le
  rw [mul_sub, mul_div_cancel₀ _ hp.ne', log_div (div_pos (sq_pos_of_pos hq') hb).ne' hp.ne',
    log_div (sq_pos_of_pos hq').ne' hb.ne', log_pow, Nat.cast_ofNat] at hh
  rw [log_div hp.ne' hb.ne', log_div hp.ne' hq'.ne']
  linarith only [hh]

theorem intermediate {q : Ω → ℝ} (hp : Supported ρ q) (hq : Supported q μ)
    (hρ : ∑ x, ρ x = 1) (hq1 : ∑ x, q x = 1) (hμ : ∑ x, μ x = 1)
    {T : ℝ} (hd : ∀ x, |q x - μ x| ≤ T * μ x) :
    kl ρ μ ≤ 2 * kl ρ q + T^2 := by
  have bound (x : Ω) : (q x - μ x)^2 / μ x ≤ T^2 * μ x := by
    rcases (hq.right x).eq_or_lt with hz | hx
    · simp [← hz]
    apply (div_le_iff₀ hx).mpr
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hd x) 2
    rwa [sq_abs, mul_pow, sq (μ x), ← mul_assoc] at h1
  calc
    _ ≤ ∑ x, (2 * (ρ x * log (ρ x / q x)) + T^2 * μ x + 2*q x - μ x - ρ x) := by
      refine sum_le_sum fun x _ => ?_
      exact (three_term (hp.left x) (hp.right x) (hq.right x)
        (hp.support x) (hq.support x)).trans (by linarith only [bound x])
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hρ, hμ, hq1, kl]
      ring

/-- Bound the marginal divergence at one chosen vertex. The two
competitors in the intermediate step are the original law and its refresh. -/
theorem marginal_bound (test : Good v K r S μ) (hr : 0 ≤ r) (hr1 : r < 1)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    {m : ℕ} (hsize : S.card ≤ m) (i : ι) (hi : i ∈ S) :
    kl (marginal (v i) ρ) (marginal (v i) μ) ≤
      (2 + K^2 * (2/(1-r))^(m-1)) * ∑ j ∈ S, residual v ρ μ {j} := by
  let f := outside v {i}
  let q := refresh f ρ μ
  have hq : ∑ x, q x = 1 := by
    rw [← marginal_sum f q, show q = refresh f ρ μ from rfl, marginal_refresh h,
      marginal_sum, hρ]
  have ht := (tv_le h hρ hμ).trans (variance test hr hr1 h hρ hμ (card_pos.mpr ⟨i,hi⟩))
  have hpow : (2/(1-r))^(S.card-1) ≤ (2/(1-r))^(m-1) := by
    have hh : 1 ≤ 2/(1-r) := by
      rw [le_div_iff₀ (show 0 < 1-r by linarith)]
      linarith
    exact pow_le_pow_right₀ hh (Nat.sub_le_sub_right hsize _)
  have hqdev : ∀ a, |marginal (v i) q a - marginal (v i) μ a| ≤
      (K * Mixing.tv ρ μ) * marginal (v i) μ a := by
    cases test with
    | intro _ _ _ amp _ _ =>
      intro a
      rw [mul_right_comm]
      exact marginal_deviation h hρ hμ f (v i) (amp i hi) a
  have hv := intermediate ((h.refresh_right f).map (v i)) ((h.refresh_left f).map (v i))
    ((marginal_sum _ _).trans hρ) ((marginal_sum _ _).trans hq)
    ((marginal_sum _ _).trans hμ) hqdev
  have hqkl : kl (marginal (v i) ρ) (marginal (v i) q) ≤
      ∑ j ∈ S, residual v ρ μ {j} :=
    (kl_marginal_le (h.refresh_right f) (v i)).trans
      (single_le_sum (fun j _ => cost_nonneg h v j) hi)
  have htv := ht.trans (mul_le_mul_of_nonneg_right hpow
    (sum_nonneg (fun j _ => cost_nonneg h v j)))
  refine hv.trans ?_
  rw [mul_pow, add_mul, mul_assoc (K^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left hqkl (by norm_num))
    (mul_le_mul_of_nonneg_left htv (sq_nonneg _))

/-- Chain rule with an upper bound that counts only sites in this pinning. -/
theorem entropy_count {m : ℕ} (test : Good v K r S μ) (hr : 0 ≤ r) (hr1 : r < 1)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (hpos : 0 < S.card) (hsize : S.card ≤ m) :
    kl ρ μ ≤ (S.card : ℝ) * (2 + K^2 * (2/(1-r))^(m-1)) * ∑ i ∈ S, residual v ρ μ {i} := by
  let C := 2 + K^2 * (2/(1-r))^(m-1)
  have hposr : 0 < 1-r := by linarith
  have hc : 2 ≤ C := le_add_of_nonneg_right (by positivity)
  have hc0 : 0 ≤ C := by linarith
  induction test generalizing ρ with
  | intro S μ fixed amp pairs child ih =>
    by_cases h1 : S.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
      rw [h1, Nat.cast_one, one_mul, ← singleton h hρ hμ i fixed]
      exact le_mul_of_one_le_left (kl_nonneg h (hρ.trans hμ.symm)) (show 1 ≤ C by linarith)
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    have hm := marginal_bound (Good.intro S μ fixed amp pairs child) hr hr1 h hρ hμ hsize i hi
    have hstep : kl ρ (refresh (v i) ρ μ) ≤
        ((S.erase i).card : ℝ) * C * ∑ j ∈ S, residual v ρ μ {j} := by
      rw [kl_conditional h]
      refine average_bound h v S i kl (mul_nonneg (by positivity) hc0) ?_
      intro a ha
      have hp := (h.map (v i)).support a ha
      exact ih i hi a hp (h.given _ _) (given_sum _ _ ha) (given_sum _ _ hp)
        (by rw [card_erase_of_mem hi]; omega) (by rw [card_erase_of_mem hi]; omega)
    rw [kl_chain h (v i)]
    refine (add_le_add hm hstep).trans_eq ?_
    have hcard : (S.card : ℝ) = ((S.erase i).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [hcard]
    unfold C
    ring

/-- The small-block entropy bound of Section 4, including all feasible
pinnings in the Good hypothesis. -/
theorem small_block {m : ℕ} (test : Good v K r S μ) (hk : 1 ≤ K)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (hpos : 0 < S.card) (hsize : S.card ≤ m) :
    kl ρ μ ≤ (m : ℝ) * (2 + K^2 * (2/(1-r))^(m-1)) * ∑ i ∈ S, residual v ρ μ {i} := by
  have hrp : 0 < 1-r := by linarith
  have hk0 : 0 < K := by linarith
  exact (entropy_count test hr hr1 h hρ hμ hpos hsize).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity))
      (sum_nonneg fun i _ => cost_nonneg h v i))

end SmallBlock
