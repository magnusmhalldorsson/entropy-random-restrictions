import EntropyBridge
import Mathlib.Tactic.Positivity

/-!
# From entropy tensorisation to random-scan mixing

The finite state space can contain forbidden states. An observation f i
records the exterior of site i. The heat bath preserves this observation
and resamples the rest according to the conditional reference distribution.

The only functional inequality assumed below is entropy tensorisation.
The total variation estimate uses the elementary Hellinger bound, which
suffices without the sharp constant in Pinsker's inequality.
-/

noncomputable section
namespace Mixing
open EntropyBridge Real Finset

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
variable {n : ℕ} {μ ρ : Ω → ℝ} {C : ℝ}

/-- A uniform mixture of n finite measures. -/
def average (p : Fin n → Ω → ℝ) (x : Ω) : ℝ := (n : ℝ)⁻¹ * ∑ i, p i x

/-- Joint measure retaining the site used to generate the sample. -/
def exposed (p : Fin n → Ω → ℝ) (z : Fin n × Ω) : ℝ := (n : ℝ)⁻¹ * p z.1 z.2

omit [Fintype Ω] in
theorem average_const (hn : 0 < n) (μ : Ω → ℝ) :
    average (fun _ : Fin n => μ) = μ := by
  have hp : (0 : ℝ) < n := by positivity
  funext x
  simp [average, hp.ne']

theorem average_mass (hn : 0 < n) (p : Fin n → Ω → ℝ)
    (hp : ∀ i, ∑ x, p i x = 1) : ∑ x, average p x = 1 := by
  have h : (0 : ℝ) < n := by positivity
  unfold average
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [hp, h.ne']

theorem project_exposed [DecidableEq Ω] (p : Fin n → Ω → ℝ) :
    marginal Prod.snd (exposed p) = average p := by
  funext x
  unfold marginal
  rw [sum_filter, Fintype.sum_prod_type]
  simp [exposed, average, mul_sum]

omit [Fintype Ω] in
theorem exposed_support (hn : 0 < n) (p : Fin n → Ω → ℝ)
    (h : ∀ i, Supported (p i) μ) :
    Supported (exposed p) (exposed (fun _ : Fin n => μ)) := by
  have ha : 0 < (n : ℝ)⁻¹ := by positivity
  refine ⟨fun z => mul_nonneg ha.le ((h z.1).left _),
    fun z => mul_nonneg ha.le ((h z.1).right _), ?_⟩
  intro z hz
  exact mul_pos ha ((h z.1).support _ (pos_of_mul_pos_right hz ha.le))

theorem average_support (hn : 0 < n) (p : Fin n → Ω → ℝ)
    (h : ∀ i, Supported (p i) μ) : Supported (average p) μ := by
  classical
  have h' := (exposed_support hn p h).map Prod.snd
  rw [project_exposed, project_exposed, average_const hn] at h'
  exact h'

/-- Convexity in the first KL argument by discarding the auxiliary uniform index. -/
theorem kl_average (hn : 0 < n) (p : Fin n → Ω → ℝ)
    (h : ∀ i, Supported (p i) μ) :
    kl (average p) μ ≤ (n : ℝ)⁻¹ * ∑ i, kl (p i) μ := by
  classical
  have h' := kl_marginal_le (exposed_support hn p h) Prod.snd
  rw [project_exposed, project_exposed, average_const hn] at h'
  apply h'.trans_eq
  unfold kl
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have ha : 0 < (n : ℝ)⁻¹ := by positivity
  simp only [exposed, mul_div_mul_left _ _ ha.ne', mul_assoc]

/-- Random-scan heat bath when f i is the exterior of site i. -/
def scan (f : Fin n → Ω → I) (μ ρ : Ω → ℝ) : Ω → ℝ :=
  average (fun i => refresh (f i) ρ μ)

/-- Each cost is the expected conditional KL divergence, by kl_conditional. -/
def Tensorises (f : Fin n → Ω → I) (μ : Ω → ℝ) (C : ℝ) : Prop :=
  ∀ ρ : Ω → ℝ, Supported ρ μ → (∑ x, ρ x) = 1 →
    kl ρ μ ≤ C * ∑ i, kl ρ (refresh (f i) ρ μ)

variable {f : Fin n → Ω → I}

omit [Fintype I] in
theorem scan_support (hn : 0 < n) (h : Supported ρ μ) (f : Fin n → Ω → I) :
    Supported (scan f μ ρ) μ :=
  average_support hn _ (fun i => h.refresh_left (f i))

theorem scan_mass (hn : 0 < n) (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1)
    (f : Fin n → Ω → I) : ∑ x, scan f μ ρ x = 1 := by
  apply average_mass hn
  intro i
  rw [← marginal_sum (f i) (refresh (f i) ρ μ), marginal_refresh h, marginal_sum, hρ]

omit [Fintype I] in
theorem scan_stationary (hn : 0 < n) (hμ : ∀ x, 0 ≤ μ x) (f : Fin n → Ω → I) :
    scan f μ μ = μ := by
  have he (i : Fin n) : refresh (f i) μ μ = μ := by
    funext x
    rcases (hμ x).eq_or_lt with hx | hx
    · simp [refresh, ← hx]
    · have hp : 0 < marginal (f i) μ (f i x) :=
        hx.trans_le (Finset.single_le_sum (fun y _ => hμ y)
          (Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩))
      simp [refresh, div_self hp.ne']
  unfold scan
  simp only [he, average_const hn]

/-- Forgetting the selected site can only increase the entropy loss.
For a specified site the exact loss follows from the KL chain rule. -/
theorem scan_drop (hn : 0 < n) (h : Supported ρ μ) (f : Fin n → Ω → I) :
    kl (scan f μ ρ) μ ≤ kl ρ μ -
      (n : ℝ)⁻¹ * ∑ i, kl ρ (refresh (f i) ρ μ) := by
  have hn' : (0 : ℝ) < n := by positivity
  apply (kl_average hn (fun i => refresh (f i) ρ μ) (fun i => h.refresh_left (f i))).trans_eq
  have step (i : Fin n) : kl (refresh (f i) ρ μ) μ =
      kl ρ μ - kl ρ (refresh (f i) ρ μ) := by
    rw [kl_refresh h, kl_chain h (f i)]
    ring
  simp only [step, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]

/-- One step contracts KL by a factor at most 1 - 1/(C n). -/
theorem scan_contraction (hn : 0 < n) (hc : 0 < C) (hat : Tensorises f μ C)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) :
    kl (scan f μ ρ) μ ≤ (1 - 1 / (C * n)) * kl ρ μ := by
  apply (scan_drop hn h f).trans
  have hn' : (0 : ℝ) < n := by positivity
  have ha := mul_le_mul_of_nonneg_left (hat ρ h hρ)
    (show 0 ≤ (C * (n : ℝ))⁻¹ by positivity)
  rw [← mul_assoc, show (C * (n : ℝ))⁻¹ * C = (n : ℝ)⁻¹ by field_simp] at ha
  rw [sub_mul, one_mul, one_div]
  exact sub_le_sub_left ha _

/-- The distribution after t individual heat-bath updates. -/
def run (f : Fin n → Ω → I) (μ ρ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => ρ
  | t + 1 => scan f μ (run f μ ρ t)

theorem run_law (hn : 0 < n) (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1)
    (f : Fin n → Ω → I) (t : ℕ) :
    Supported (run f μ ρ t) μ ∧ ∑ x, run f μ ρ t x = 1 := by
  induction t with
  | zero => exact ⟨h, hρ⟩
  | succ t ih => exact ⟨scan_support hn ih.1 f, scan_mass hn ih.1 ih.2 f⟩

/-- Exponential decay from arbitrary supported starts, without strict positivity. -/
theorem kl_decay (hn : 0 < n) (hc : 0 < C) (hat : Tensorises f μ C)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1) (t : ℕ) :
    kl (run f μ ρ t) μ ≤ exp (-(t : ℝ) / (C * n)) * kl ρ μ := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    obtain ⟨hs, hm⟩ := run_law hn h hρ f t
    have hp := kl_nonneg hs (hm.trans hμ.symm)
    have hex : 1 - 1 / (C * n) ≤ exp (-(1 / (C * n))) := by
      linarith only [Real.add_one_le_exp (-(1 / (C * n)))]
    apply (scan_contraction hn hc hat hs hm).trans
    apply (mul_le_mul_of_nonneg_right hex hp).trans
    apply (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq
    rw [← mul_assoc, ← exp_add, Nat.cast_succ]
    congr 2
    ring

/-- Total variation distance on a finite space. -/
def tv (ρ μ : Ω → ℝ) : ℝ := (∑ x, |ρ x - μ x|) / 2

private theorem hellinger_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a → 0 < b) :
    (√a - √b) ^ 2 ≤ a * log (a / b) - a + b := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, Real.sq_sqrt hb]
  have p := Real.sqrt_pos.mpr h
  have q := Real.sqrt_pos.mpr (hs h)
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos q p)) p.le
  rw [Real.log_div q.ne' p.ne', Real.log_sqrt hb, Real.log_sqrt ha, mul_sub (√a) (√b / √a) 1,
    mul_div_cancel₀ _ p.ne', mul_one] at hlog
  have aux := mul_le_mul_of_nonneg_left hlog p.le
  rw [← mul_assoc, Real.mul_self_sqrt ha] at aux
  rw [Real.log_div h.ne' (hs h).ne']
  linarith only [aux, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- A squared TV estimate proved directly for supported finite probabilities. -/
theorem tv_sq_le_kl (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1) :
    tv ρ μ ^ 2 ≤ kl ρ μ := by
  let u := fun x => |√(ρ x) - √(μ x)|
  let v := fun x => √(ρ x) + √(μ x)
  have hu : (∑ x, u x ^ 2) ≤ kl ρ μ := by
    calc
      _ ≤ ∑ x, (ρ x * log (ρ x / μ x) - ρ x + μ x) := by
        refine sum_le_sum fun x _ => ?_
        dsimp [u]
        rw [sq_abs]
        exact hellinger_term (h.left x) (h.right x) (h.support x)
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hρ, hμ, sub_add_cancel, kl]
  have hv : (∑ x, v x ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ x, (2 * ρ x + 2 * μ x) := by
        refine sum_le_sum fun x _ => ?_
        dsimp [v]
        linarith only [sq_nonneg (√(ρ x) - √(μ x)), Real.sq_sqrt (h.left x),
          Real.sq_sqrt (h.right x)]
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hρ, hμ]; norm_num
  have hid (x : Ω) : |ρ x - μ x| = u x * v x := by
    have hvx : 0 ≤ v x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg hvx]
    unfold u v
    rw [← abs_mul, sub_mul, mul_add, mul_add, Real.mul_self_sqrt (h.left x),
      Real.mul_self_sqrt (h.right x)]
    congr 1
    ring
  have hsum := (Finset.sum_mul_sq_le_sq_mul_sq univ u v).trans
    (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (kl_nonneg h (hρ.trans hμ.symm)))
  unfold tv
  simp only [hid]
  linarith only [hsum]

/-- TV bound after a specified number of random single-site updates. -/
theorem tv_decay (hn : 0 < n) (hc : 0 < C) (hat : Tensorises f μ C)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1) (t : ℕ) :
    tv (run f μ ρ t) μ ^ 2 ≤ exp (-(t : ℝ) / (C * n)) * kl ρ μ := by
  obtain ⟨hs, hm⟩ := run_law hn h hρ f t
  exact (tv_sq_le_kl hs hm hμ).trans (kl_decay hn hc hat h hρ hμ t)

/-- An explicit mixing estimate. L is any positive upper bound on initial KL. -/
theorem mixing (hn : 0 < n) (hc : 0 < C) (hat : Tensorises f μ C)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    {L ε : ℝ} (hL : 0 < L) (hinit : kl ρ μ ≤ L) (he : 0 < ε) {t : ℕ}
    (ht : C * n * (log L + 2 * log (1 / ε)) ≤ (t : ℝ)) :
    tv (run f μ ρ t) μ ≤ ε := by
  have hn' : (0 : ℝ) < n := by positivity
  have hex : exp (-(t : ℝ) / (C * n)) ≤ ε ^ 2 / L := by
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    rw [log_div (sq_pos_of_pos he).ne' hL.ne', log_pow, Nat.cast_ofNat]
    rw [one_div, log_inv] at ht
    apply (div_le_iff₀ (mul_pos hc hn')).2
    linarith only [ht]
  have hsq := (tv_decay hn hc hat h hρ hμ t).trans
    (mul_le_mul hex hinit (kl_nonneg h (hρ.trans hμ.symm)) (by positivity))
  rw [div_mul_cancel₀ _ hL.ne'] at hsq
  exact le_of_sq_le_sq hsq he.le

section PointStarts

variable [DecidableEq Ω]

/-- Deterministic start at a state x. -/
def point (x y : Ω) : ℝ := if y = x then 1 else 0

theorem point_kl (x : Ω) (μ : Ω → ℝ) : kl (point x) μ = -log (μ x) := by
  unfold kl
  rw [sum_eq_single x]
  · simp [point, one_div]
  · intro y _ hy
    simp [point, hy]
  · simp

/-- A bound uniform over all feasible starts whenever each positive
stationary atom has negative log probability at most L. -/
theorem worst_start (hn : 0 < n) (hc : 0 < C) (hat : Tensorises f μ C)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    {L ε : ℝ} (hL : 0 < L) (hinit : ∀ x, 0 < μ x → -log (μ x) ≤ L)
    (he : 0 < ε) {t : ℕ} (ht : C * n * (log L + 2 * log (1 / ε)) ≤ (t : ℝ))
    (x : Ω) (hx : 0 < μ x) : tv (run f μ (point x) t) μ ≤ ε := by
  have hs : Supported (point x) μ := by
    refine ⟨fun y => by unfold point; split <;> norm_num, hμ0, ?_⟩
    intro y hy
    by_cases hxy : y = x
    · exact hxy.symm ▸ hx
    · simp [point, hxy] at hy
  exact mixing hn hc hat hs (by simp [point]) hμ hL
    (by rw [point_kl]; exact hinit x hx) he ht

/-- In particular, a uniform law on at most q^n feasible states satisfies the
atom hypothesis. When q ≤ 3n the result is the explicit 3 C n log(n/ε)
bound. The argument also allows non-uniform laws with the same lower mass. -/
theorem polynomial_alphabet (hn : 2 ≤ n) (hc : 0 < C) (hat : Tensorises f μ C)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    {q ε : ℝ} (hq : 1 < q) (hqn : q ≤ 3 * n)
    (hatom : ∀ x, 0 < μ x → 1 / q ^ n ≤ μ x)
    (he : 0 < ε) (he' : ε ≤ 1 / 2) {t : ℕ}
    (ht : 3 * C * n * log ((n : ℝ) / ε) ≤ (t : ℝ))
    (x : Ω) (hx : 0 < μ x) : tv (run f μ (point x) t) μ ≤ ε := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : 0 < q := by linarith
  have hL := mul_pos hn' (Real.log_pos hq)
  have hinit (y : Ω) (hy : 0 < μ y) : -log (μ y) ≤ (n : ℝ) * log q := by
    have hp := log_le_log (show 0 < 1 / q ^ n by positivity) (hatom y hy)
    rw [one_div, log_inv, log_pow] at hp
    linarith
  apply worst_start hn0 hc hat hμ0 hμ hL hinit he _ x hx
  apply le_trans _ ht
  have hu : log ((n : ℝ) * log q) ≤ log 3 + 2 * log n := by
    have h' : (n : ℝ) * log q ≤ 3 * (n : ℝ) ^ 2 := by
      have h'' := (Real.log_le_self hq'.le).trans hqn
      linarith only [mul_le_mul_of_nonneg_left h'' hn'.le]
    have hl := log_le_log hL h'
    rw [log_mul (by norm_num) (sq_pos_of_pos hn').ne', log_pow, Nat.cast_ofNat] at hl
    exact hl
  have h3 := log_le_log (show (0 : ℝ) < 3 by norm_num)
    (show 3 ≤ (n : ℝ) / ε from (le_div_iff₀ he).2 (by linarith))
  have htime : log ((n : ℝ) * log q) + 2 * log (1 / ε) ≤ 3 * log ((n : ℝ) / ε) := by
    rw [one_div, log_inv, log_div hn'.ne' he.ne']
    rw [log_div hn'.ne' he.ne'] at h3
    linarith only [hu, h3]
  linarith only [mul_le_mul_of_nonneg_left htime (mul_pos hc hn').le]

end PointStarts

end Mixing
