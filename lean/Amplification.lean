import CoverWarm
import Pinned

/-!
# From amplification under pinnings to an explicit mixing time

The hypothesis compares the one-site conditional at a complete exterior
with the one-site marginal after any feasible pinning. We multiply through
by the exterior mass, treating null fibres separately. The resulting estimate
is precisely what the covering-schedule argument needs.

For log K ≤ c n^d, replacing K by exp((1+c)n^d) also covers K = 1.
The time bound counts individual updates and allows every supported start.
-/
noncomputable section
namespace Global
open EntropyBridge CoverWarm Finset

variable {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    {n : ℕ} {v : Fin n → Ω → X} {μ ρ : Ω → ℝ} {K C c d ε : ℝ} {t : ℕ}

/-- A test of the reference law alone. Null exteriors give a zero conditional. -/
def Amplify (v : Fin n → Ω → X) (μ : Ω → ℝ) (K : ℝ) : Prop :=
  ∀ S π, Pin v μ S π → ∀ i ∈ S, ∀ a z,
    marginal (v i) (given (outside v {i}) π z) a ≤ K * marginal (v i) π a

theorem Amplify.mono {K' : ℝ} (h : Amplify v μ K) (hμ : ∀ x, 0 ≤ μ x)
    (hk : K ≤ K') : Amplify v μ K' := by
  intro S π hp i hi a z
  refine (h S π hp i hi a z).trans (mul_le_mul_of_nonneg_right hk ?_)
  exact sum_nonneg fun x _ => pin_nonneg hμ hp x

omit [Fintype Ω] [DecidableEq X] in
theorem agreement (v : Fin n → Ω → X) (S : Finset (Fin n)) (x y : Ω) :
    outside v Sᶜ x = outside v Sᶜ y ↔ ∀ i ∈ S, v i x = v i y := by
  constructor
  · intro h i hi
    simpa [outside,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp [outside, hi, h i hi]
    · simp [outside, hi]

theorem mass_eq (v : Fin n → Ω → X) (μ : Ω → ℝ) (S : Finset (Fin n)) (y : Ω) :
    mass v S y μ = marginal (outside v Sᶜ) μ (outside v Sᶜ y) := by
  simp only [mass, CoverWarm.restrict, marginal, sum_filter, agreement]

theorem pattern_pin (v : Fin n → Ω → X) (S : Finset (Fin n)) (y : Ω)
    (hm : 0 < mass v S y μ) :
    Pin v μ Sᶜ (fun x => CoverWarm.restrict v S y μ x / mass v S y μ) := by
  rw [mass_eq] at hm
  refine ⟨outside v Sᶜ y, hm, ?_⟩
  funext x
  simp only [given, CoverWarm.restrict, agreement, mass_eq]
  split <;> simp

theorem insert_marginal (v : Fin n → Ω → X) (S : Finset (Fin n)) (y : Ω)
    (μ : Ω → ℝ) (i : Fin n) :
    mass v (insert i S) y μ = marginal (v i) (CoverWarm.restrict v S y μ) (v i y) := by
  rw [marginal, sum_filter, mass]
  refine sum_congr rfl fun x _ => ?_
  simp only [CoverWarm.restrict, forall_mem_insert]
  by_cases h : v i x = v i y <;> simp [h]

theorem insert_joint (v : Fin n → Ω → X) (S : Finset (Fin n)) (y : Ω)
    (μ : Ω → ℝ) (i : Fin n) (z : Fin n → Option X) :
    marginal (outside v {i}) (CoverWarm.restrict v (insert i S) y μ) z =
    marginal (fun x => (outside v {i} x, v i x)) (CoverWarm.restrict v S y μ) (z, v i y) := by
  simp only [marginal, sum_filter, Prod.mk.injEq]
  refine sum_congr rfl fun x _ => ?_
  simp only [CoverWarm.restrict, forall_mem_insert]
  by_cases hz : outside v {i} x = z <;> by_cases hx : v i x = v i y <;> simp [hz,hx]

theorem normalize_marginal {I : Type*} [DecidableEq I] (f : Ω → I)
    (r : Ω → ℝ) (a : ℝ) (z : I) :
    marginal f (fun x => r x / a) z = marginal f r z / a := by
  simp only [marginal, div_eq_mul_inv, sum_mul]

/-- Convert the ordinary conditional probability ratio into the equivalent
unnormalised fibre inequality for the covering proof. -/
theorem amplify_cover (h : Amplify v μ K) (hμ : ∀ x, 0 ≤ μ x) :
    Amplification (fun i => outside v {i}) v μ K := by
  intro i S hi y z
  rw [insert_marginal, insert_joint]
  let p := CoverWarm.restrict v S y μ
  let f := outside v {i}
  let m := mass v S y μ
  have hp (x : Ω) : 0 ≤ p x := by
    unfold p CoverWarm.restrict
    split
    · exact hμ x
    · exact le_rfl
  have hle : marginal (fun x => (f x, v i x)) p (z, v i y) ≤ marginal f p z := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hp x)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (mem_filter.mp hx).2).1⟩
  rcases (sum_nonneg (s := univ.filter (fun x => f x = z))
    (fun x _ => hp x)).eq_or_lt with hz | hz
  · change 0 = marginal f p z at hz
    exact hle.trans_eq (show marginal f p z = _ from by
      change marginal f p z = _ * marginal f p z
      rw [← hz, mul_zero])
  · have hm : 0 < m := hz.trans_le (sum_le_univ_sum_of_nonneg hp)
    have hb := h _ _ (pattern_pin v S y hm) i (mem_compl.mpr hi) (v i y) z
    rw [marginal_given, normalize_marginal, normalize_marginal, normalize_marginal,
      div_div_div_cancel_right₀ hm.ne'] at hb
    exact (div_le_iff₀ hz).mp hb

omit [Fintype Ω] [DecidableEq X] in
theorem outside_exterior (v : Fin n → Ω → X) :
    Exterior (fun i => outside v {i}) v := by
  intro i x y h k hk
  simpa [outside, hk] using congrFun h k

open Real

/-- Split the explicit update count into a covering stage and a contraction
stage. The additive overhead of rounding the first stage is included. -/
theorem split_time (hn : 0 < n) (hc : 0 < C) (hc0 : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/2)
    (ht : (4 + C * (2*c+d+5)) * n * log (n/ε) ≤ (t : ℝ)) :
    ∃ t₀ t₁ : ℕ, t = t₀ + t₁ ∧
      (n : ℝ) * log (2 * n / ε) ≤ (t₀ : ℝ) ∧
      C * n * (log (n * log (exp ((1+c)*(n:ℝ)^d))) + 2 * log (2 / ε)) ≤ (t₁ : ℝ) := by
  let L := log ((n : ℝ) / ε)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have htwo : log 2 ≤ L := log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hhalf : 1/2 ≤ L := by
    have hh := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [hh,htwo]
  have hL : 0 ≤ L := by linarith
  have hl : log (n:ℝ) ≤ L := by
    apply log_le_log hnp
    exact (le_div_iff₀ he).mpr (mul_le_of_le_one_right hnp.le (by linarith))
  have hi : log (1/ε) ≤ L :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right hn1 he.le)
  let t₀ := ⌈2*(n:ℝ)*L⌉₊
  have hfirst : (n:ℝ) * log (2 * n / ε) ≤ (t₀:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    rw [mul_div_assoc, log_mul (by norm_num) (div_pos hnp he).ne']
    change (n:ℝ) * (log 2 + L) ≤ 2 * n * L
    linarith only [mul_le_mul_of_nonneg_left htwo hnp.le]
  have hup : (t₀:ℝ) ≤ 4*n*L := by
    have hr := Nat.ceil_lt_add_one (show 0 ≤ 2*(n:ℝ)*L by positivity)
    have hnl : (1:ℝ)* (1/2) ≤ n*L :=
      mul_le_mul hn1 hhalf (by norm_num) hnp.le
    dsimp [t₀]
    linarith only [hr,hnl]
  have htail : (t₀:ℝ) + C * n * ((2*c+d+5)*L) ≤ t := by
    change (4+C*(2*c+d+5)) * (n:ℝ) * L ≤ t at ht
    linarith only [hup, ht]
  have hle : t₀ ≤ t := Nat.cast_le (α := ℝ) |>.mp
    ((le_add_of_nonneg_right (show 0 ≤ C * n * ((2*c+d+5)*L) by positivity)).trans htail)
  refine ⟨t₀, t-t₀, (Nat.add_sub_of_le hle).symm, hfirst, ?_⟩
  rw [Nat.cast_sub hle]
  have hz : log ((n:ℝ)*log (exp ((1+c)*(n:ℝ)^d))) + 2 * log (2/ε) ≤
      (2*c+d+5)*L := by
    rw [log_exp, log_mul hnp.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_rpow hnp, show 2 / ε = 2 * (1 / ε) by ring, log_mul (by norm_num) (by positivity)]
    have hc' := log_le_sub_one_of_pos (show (0:ℝ) < 1+c by positivity)
    linarith only [hc', hl, mul_le_mul_of_nonneg_left hl hd, htwo, hi,
      mul_le_mul_of_nonneg_left hhalf hc0]
  exact (mul_le_mul_of_nonneg_left hz (mul_nonneg hc.le hnp.le)).trans (le_sub_iff_add_le'.mpr htail)

/-- A supported initial distribution is arbitrary, in particular it can be
a point mass at any feasible assignment. Time counts single-site updates. -/
theorem mixing_time [Fintype X] (hn : 0 < n) (hc : 0 < C) (hat : AT v univ μ C)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (ha : Amplify v μ K) (hk : 1 ≤ K) (hc0 : 0 ≤ c) (hd : 0 ≤ d)
    (hg : Real.log K ≤ c*(n:ℝ)^d)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (he : 0 < ε) (he' : ε ≤ 1/2)
    (ht : (4+C*(2*c+d+5)) * n * Real.log (n/ε) ≤ (t:ℝ)) :
    Mixing.tv (Mixing.run (fun i => outside v {i}) μ ρ t) μ ≤ ε := by
  let K' := exp ((1+c)*(n:ℝ)^d)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hK' : 1 < K' := one_lt_exp_iff.mpr (by positivity)
  have hKK : K ≤ K' :=
    (log_le_iff_le_exp (zero_lt_one.trans_le hk)).mp
      (hg.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  obtain ⟨t₀, t₁, heq, hfirst, hsecond⟩ := split_time hn hc hc0 hd he he' ht
  rw [heq]
  exact CoverWarm.mixing hn hc hat (outside_exterior v)
    (amplify_cover (ha.mono h.right hKK) h.right) hK' hv h hρ hμ he hfirst hsecond

end Global
