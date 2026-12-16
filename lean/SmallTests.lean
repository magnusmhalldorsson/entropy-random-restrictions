import SmallBlock
import Pinned

/-!
# The small-block hypotheses as direct tests on feasible pinning laws

Maximal correlation tests ordinary real functions of two distinct sites,
only when both variances are positive. Conditioning on a site inside a
pinned block gives exactly the exterior pinning of the smaller free set.
-/
noncomputable section
namespace SmallTests
open EntropyBridge Finset

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X]
  {π μ ρ : Ω → ℝ} {v : ι → Ω → X} {S T : Finset ι} {K r : ℝ}

def cov (π f g : Ω → ℝ) :=
  (∑ x, π x * (f x * g x)) - (∑ x, π x * f x) * (∑ x, π x * g x)

def var (π f : Ω → ℝ) := (∑ x, π x * f x ^ 2) - (∑ x, π x * f x)^2

/-- No restriction for a constant site, as in the conventional definition
of maximal correlation. The numerator is the absolute covariance. -/
def MaxCorr (π : Ω → ℝ) (u w : Ω → X) (r : ℝ) : Prop :=
  ∀ f g : X → ℝ, 0 < var π (f ∘ u) → 0 < var π (g ∘ w) →
    |cov π (f ∘ u) (g ∘ w)| / (√(var π (f ∘ u)) * √(var π (g ∘ w))) ≤ r

def centre (π f : Ω → ℝ) (x : Ω) :=
  √(π x) * (f x - ∑ z, π z * f z)

theorem centred_cov (h : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (f g : Ω → ℝ) :
    (∑ x, centre π f x * centre π g x) = cov π f g := by
  let a := ∑ x, π x * f x
  let b := ∑ x, π x * g x
  calc
    _ = ∑ x, (π x * (f x * g x) - (π x * f x)*b - (π x * g x)*a + π x*(a*b)) := by
      refine sum_congr rfl fun x _ => ?_
      unfold centre
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (h x)]
      unfold a b
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hn, a, b, cov]
      ring

theorem centred_var (h : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (f : Ω → ℝ) :
    (∑ x, centre π f x ^ 2) = var π f := by
  simpa only [cov, var, sq] using centred_cov h hn f f

theorem var_nonneg (h : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (f : Ω → ℝ) :
    0 ≤ var π f := by
  rw [← centred_var h hn]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype X] [DecidableEq X] in
theorem pair {u w : Ω → X} (h : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1)
    (hr : 0 ≤ r) (hc : MaxCorr π u w r) : SmallBlock.Pair π u w r := by
  intro f g
  let F := f ∘ u
  let G := g ∘ w
  change 2 * cov π F G ≤ r * (var π F + var π G)
  have hF := var_nonneg h hn F
  have hG := var_nonneg h hn G
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (centre π F) (centre π G)
  rw [centred_cov h hn, centred_var h hn, centred_var h hn] at hcs
  by_cases hz : var π F = 0 ∨ var π G = 0
  · have hz' : cov π F G = 0 := by
      rcases hz with hf|hg
      · rw [hf, zero_mul] at hcs
        exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      · rw [hg, mul_zero] at hcs
        exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    rw [hz', mul_zero]
    exact mul_nonneg hr (add_nonneg hF hG)
  push_neg at hz
  have hp := hF.lt_of_ne (Ne.symm hz.1)
  have hq := hG.lt_of_ne (Ne.symm hz.2)
  have ht := (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hq))).mp
    (hc f g hp hq)
  have hle : 2 * (√(var π F) * √(var π G)) ≤ var π F + var π G := by
    linarith only [sq_nonneg (√(var π F) - √(var π G)), Real.sq_sqrt hF, Real.sq_sqrt hG]
  have h1 := (le_abs_self _).trans ht
  linarith only [h1, mul_le_mul_of_nonneg_left hle hr]

/- Passing from a pinning of the exterior of S to a pinning of the
exterior of S minus one site, while keeping the same feasible assignment. -/
omit [Fintype X] in
theorem pin_more (hμ : ∀ x, 0 ≤ μ x) (hp : Global.Pin v μ S π)
    (i : ι) {a : X} (ha : 0 < marginal (v i) π a) :
    Global.Pin v μ (S.erase i) (given (v i) π a) := by
  have hπ := Global.pin_nonneg hμ hp
  obtain ⟨x, hx, hx'⟩ : ∃ x, 0 < π x ∧ v i x = a := by
    by_contra! hh
    refine (not_le.mpr ha) (sum_nonpos fun x hx => ?_)
    exact not_lt.mp (fun hx' => hh x hx' (mem_filter.mp hx).2)
  let f := outside v (S.erase i)
  have he (y) (hy : 0 < π y) : f y = f x ↔ v i y = a := by
    constructor
    · intro h
      simpa [f, outside, hx'] using congrFun h i
    intro h
    funext j
    by_cases hj : j = i
    · subst j
      simp [f, outside, h, hx']
    · simpa [f, outside, hj] using congrFun (Global.pin_fixed hp y x hy hx) j
  have hm : marginal f π (f x) = marginal (v i) π a := by
    unfold marginal
    rw [sum_filter, sum_filter]
    apply sum_congr rfl
    intro y _
    rcases (hπ y).eq_or_lt with hy | hy
    · simp [← hy]
    · simp only [he y hy]
  have hg : given (v i) π a = given f π (f x) := by
    funext y
    unfold given
    rw [hm]
    rcases (hπ y).eq_or_lt with hy | hy
    · simp [← hy]
    · simp only [he y hy]
  rw [hg]
  exact Global.pin_closed hp (erase_subset i S) (hm.symm ▸ ha : 0 < marginal f π (f x))

/-- The two uniform tests under all feasible pinnings of a block, including
the assignment of its exterior. All quantifiers involve reference laws. -/
def Test (v : ι → Ω → X) (μ : Ω → ℝ) (S : Finset ι) (K r : ℝ) : Prop :=
  ∀ T ⊆ S, ∀ π, Global.Pin v μ T π →
    (∀ i ∈ T, ∀ a z, marginal (v i) (given (outside v {i}) π z) a ≤ K * marginal (v i) π a) ∧
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → MaxCorr π (v i) (v j) r)

omit [Fintype X] in
/-- The tests at all feasible exteriors supply the entire recursive family. -/
theorem Test.good (test : Test v μ S K r) (hμ : ∀ x, 0 ≤ μ x) (hr : 0 ≤ r)
    (ht : T ⊆ S) (hp : Global.Pin v μ T π) : SmallBlock.Good v K r T π := by
  induction T using Finset.strongInductionOn generalizing π with
  | _ T ih =>
    obtain ⟨amplification, correlation⟩ := test T ht π hp
    refine SmallBlock.Good.intro T π (Global.pin_fixed hp) amplification ?_ ?_
    · exact fun i hi j hj hne =>
        pair (Global.pin_nonneg hμ hp) (Global.pin_norm hp) hr (correlation i hi j hj hne)
    · intro i hi a ha
      exact ih (T.erase i) (erase_ssubset hi) ((erase_subset i T).trans ht)
        (pin_more hμ hp i ha)

/-- Average the small-block bound over the exterior, under the competitor. -/
theorem Test.bound {m : ℕ} (test : Test v μ S K r) (hk : 1 ≤ K) (hr : 0 ≤ r)
    (hr1 : r < 1) (hpos : 0 < S.card) (hsize : S.card ≤ m) (h : Supported ρ μ) :
    residual v ρ μ S ≤ (m : ℝ) * (2 + K^2 * (2/(1-r))^(m-1)) *
      ∑ i ∈ S, residual v ρ μ {i} := by
  refine Global.conditional_AT h v ?_
  intro y hy τ hτ hn
  have hp : Global.Pin v μ S (given (outside v S) μ y) := ⟨y, hy, rfl⟩
  exact SmallBlock.small_block (test.good h.right hr (Subset.refl S) hp) hk hr hr1
    hτ hn (given_sum _ _ hy) hpos hsize

/-- A singleton costs exactly one. For all larger blocks C may be a common
upper bound for the explicit constant from the two small-block tests. -/
inductive Block (v : ι → Ω → X) (μ : Ω → ℝ) (S : Finset ι) (C : ℝ) : Prop where
  | singleton (hcard : S.card = 1) (hc : 1 ≤ C)
  | tested {m : ℕ} {K r : ℝ} (hpos : 0 < S.card) (hsize : S.card ≤ m)
      (hk : 1 ≤ K) (hr : 0 ≤ r) (hr1 : r < 1)
      (hc : (m : ℝ) * (2 + K^2 * (2/(1-r))^(m-1)) ≤ C) (test : Test v μ S K r)

theorem Block.bound {C : ℝ} (test : Block v μ S C) (h : Supported ρ μ) :
    residual v ρ μ S ≤ C * ∑ i ∈ S, residual v ρ μ {i} := by
  cases test with
  | singleton hcard hc =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hcard
    rw [sum_singleton]
    exact le_mul_of_one_le_left (Global.residual_nonneg h v _) hc
  | tested hpos hsize hk hr hr1 hc ht =>
    exact (ht.bound hk hr hr1 hpos hsize h).trans
      (mul_le_mul_of_nonneg_right hc (Global.cost_nonneg h v S))

end SmallTests
