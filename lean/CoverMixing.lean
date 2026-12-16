import CoverLaw

/-!
# Burn-in by covering all sites

A covering schedule gives a uniformly bounded density, with no lower bound
on stationary atoms. Inductively average over the next uniform site and
charge for each unvisited coordinate. This avoids enumerating schedules
or conditioning on an event of possibly zero probability.
-/

noncomputable section
namespace CoverMixing

open Mixing EntropyBridge Real Finset

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
variable {n : ℕ} {μ ρ : Ω → ℝ} {C K : ℝ} {f : Fin n → Ω → I}

omit [Fintype I] in
theorem follow_append_site (f : Fin n → Ω → I) (μ ρ : Ω → ℝ) (l : List (Fin n))
    (i : Fin n) : follow f μ ρ (l ++ [i]) = refresh (f i) (follow f μ ρ l) μ := by
  induction l generalizing ρ with
  | nil => rfl
  | cons j l ih => exact ih _

omit [Fintype I] in
theorem refresh_average (g : Ω → I) (μ : Ω → ℝ) (p : Fin n → Ω → ℝ) :
    refresh g (average p) μ = average (fun i => refresh g (p i) μ) := by
  have hm (a : I) : marginal g (average p) a =
      (n : ℝ)⁻¹ * ∑ i, marginal g (p i) a := by
    unfold marginal average
    rw [← Finset.mul_sum, Finset.sum_comm]
  funext x
  simp only [refresh, hm, average, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

omit [Fintype I] in
theorem scan_average (f : Fin n → Ω → I) (μ : Ω → ℝ) (p : Fin n → Ω → ℝ) :
    scan f μ (average p) = average (fun i => scan f μ (p i)) := by
  unfold scan
  simp only [refresh_average]
  funext x
  unfold average
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype I] in
theorem run_average (f : Fin n → Ω → I) (μ : Ω → ℝ) (p : Fin n → Ω → ℝ) (t : ℕ) :
    run f μ (average p) t = average (fun i => run f μ (p i) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, scan_average]; rfl

omit [Fintype I] in
theorem run_first (f : Fin n → Ω → I) (μ ρ : Ω → ℝ) (t : ℕ) :
    run f μ ρ (t+1) = run f μ (scan f μ ρ) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl

theorem tv_average (hn : 0 < n) (p : Fin n → Ω → ℝ) (μ : Ω → ℝ) :
    tv (average p) μ ≤ (n : ℝ)⁻¹ * ∑ i, tv (p i) μ := by
  have ha : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have h (x : Ω) : |average p x - μ x| ≤ (n : ℝ)⁻¹ * ∑ i, |p i x - μ x| := by
    have he : average p x - μ x = (n : ℝ)⁻¹ * ∑ i, (p i x - μ x) := by
      rw [sum_sub_distrib, mul_sub]
      exact congrArg (fun y => average p x - y) (congrFun (average_const hn μ).symm x)
    rw [he, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha
  unfold tv
  apply (div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x)
    (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]

theorem tv_unit (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1) :
    tv ρ μ ≤ 1 := by
  have hu (x : Ω) : |ρ x - μ x| ≤ ρ x + μ x := by
    rw [abs_le]
    constructor <;> linarith [h.left x, h.right x]
  have hh := sum_le_sum (s := univ) fun x _ => hu x
  rw [sum_add_distrib, hρ, hμ] at hh
  unfold tv
  linarith

theorem density_kl (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1)
    (hd : ∀ x, ρ x ≤ K ^ n * μ x) : kl ρ μ ≤ n * log K := by
  calc
    _ ≤ ∑ x, ρ x * log (K ^ n) := by
      refine sum_le_sum fun x _ => ?_
      rcases (h.left x).eq_or_lt with hz | hp
      · simp [← hz]
      have hq := h.support x hp
      exact mul_le_mul_of_nonneg_left
        (log_le_log (div_pos hp hq) ((div_le_iff₀ hq).2 (hd x))) hp.le
    _ = _ := by rw [← sum_mul, hρ, one_mul, log_pow]

/-- Number of sites the schedule has not yet visited. -/
def missed (l : List (Fin n)) : ℝ := ∑ i : Fin n, if i ∈ l then (0 : ℝ) else 1

theorem missed_sum (l : List (Fin n)) :
    (∑ i : Fin n, missed (l ++ [i])) = ((n : ℝ) - 1) * missed l := by
  have h (i j : Fin n) :
      (if j ∈ l ++ [i] then (0 : ℝ) else 1) =
        (if j ∈ l then (0 : ℝ) else 1) -
          (if j = i then (if j ∈ l then (0 : ℝ) else 1) else 0) := by
    by_cases hj : j ∈ l <;> by_cases he : j = i <;> simp [hj, he]
  unfold missed
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem missed_one {l : List (Fin n)} (h : ¬ ∀ i, i ∈ l) : 1 ≤ missed l := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hs : ∀ j : Fin n, 0 ≤ (if j ∈ l then (0 : ℝ) else 1) :=
    fun j => by split <;> norm_num
  simpa [hi] using (Finset.single_le_sum (f := fun j => if j ∈ l then (0 : ℝ) else 1)
    (fun j _ => hs j) (mem_univ i))

/-- Allow t further random choices before the final s heat-bath steps.
A covered schedule is charged ε. An uncovered one is charged at most one
extra unit per site still missing. -/
theorem burn_prefix (hn : 0 < n) (hμ : ∑ x, μ x = 1) {s : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (cover : ∀ l : List (Fin n), (∀ i, i ∈ l) → tv (run f μ (follow f μ ρ l) s) μ ≤ ε)
    (l : List (Fin n)) (h : Supported (follow f μ ρ l) μ) (hm : ∑ x, follow f μ ρ l x = 1)
    (t : ℕ) : tv (run f μ (follow f μ ρ l) (t+s)) μ ≤
      ε + missed l * (1 - (n : ℝ)⁻¹) ^ t := by
  have hn' : (0 : ℝ) < n := by positivity
  induction t generalizing l with
  | zero =>
    rw [Nat.zero_add, pow_zero, mul_one]
    by_cases hc : ∀ i, i ∈ l
    · exact (cover l hc).trans (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => by split <;> norm_num))
    · obtain ⟨ha, hb⟩ := run_law hn h hm f s
      exact (tv_unit ha hb hμ).trans ((missed_one hc).trans (le_add_of_nonneg_left he))
  | succ t ih =>
    rw [Nat.succ_add, run_first, scan, run_average]
    apply (tv_average hn _ μ).trans
    have step (i : Fin n) :
        tv (run f μ (refresh (f i) (follow f μ ρ l) μ) (t+s)) μ ≤
          ε + missed (l ++ [i]) * (1 - (n : ℝ)⁻¹) ^ t := by
      rw [← follow_append_site]
      apply ih
      · rw [follow_append_site]
        exact h.refresh_left _
      · rw [follow_append_site, ← marginal_sum (f i) (refresh (f i) (follow f μ ρ l) μ),
          marginal_refresh h, marginal_sum, hm]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => step i))
      (inv_nonneg.mpr hn'.le)).trans_eq
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul,
      missed_sum, pow_succ]
    field_simp

/-- Combined finite bound, without any minimum stationary probability. -/
theorem cover_bound (hn : 0 < n) (hc : 0 < C) (hat : Tensorises f μ C)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (hK : 1 < K) (hd : ∀ l : List (Fin n), (∀ i, i ∈ l) →
      ∀ x, follow f μ ρ l x ≤ K ^ n * μ x)
    {ε : ℝ} (he : 0 < ε) {s : ℕ}
    (hs : C * n * (log (n * log K) + 2 * log (1 / ε)) ≤ (s : ℝ))
    (t : ℕ) :
    tv (run f μ ρ (t+s)) μ ≤ ε + n * (1 - (n : ℝ)⁻¹) ^ t := by
  have hn' : (0 : ℝ) < n := by positivity
  have hlaw (l : List (Fin n)) : Supported (follow f μ ρ l) μ ∧ ∑ x, follow f μ ρ l x = 1 := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨h, hρ⟩
    | append_singleton l i ih =>
      rw [follow_append_site]
      refine ⟨ih.1.refresh_left _, ?_⟩
      rw [← marginal_sum (f i) (refresh (f i) (follow f μ ρ l) μ), marginal_refresh ih.1,
        marginal_sum, ih.2]
  have hcover (l : List (Fin n)) (hl : ∀ i, i ∈ l) :
      tv (run f μ (follow f μ ρ l) s) μ ≤ ε := by
    obtain ⟨h1, h2⟩ := hlaw l
    exact mixing hn hc hat h1 h2 hμ (mul_pos hn' (log_pos hK))
      (density_kl h1 h2 (hd l hl)) he hs
  simpa [follow, missed] using (burn_prefix hn hμ he.le hcover [] h hρ t)

/-- The standard coupon-collector tail estimate in update units. -/
theorem coupon (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) {t : ℕ}
    (ht : (n : ℝ) * log (n / δ) ≤ (t : ℝ)) :
    (n : ℝ) * (1 - (n : ℝ)⁻¹) ^ t ≤ δ := by
  have hn' : (0 : ℝ) < n := by positivity
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have haa : 0 ≤ 1 - (n : ℝ)⁻¹ := by
    rw [← one_div, sub_nonneg, div_le_iff₀ hn', one_mul]
    exact hone
  have hbb : 1 - (n : ℝ)⁻¹ ≤ exp (-(n : ℝ)⁻¹) := by
    linarith only [Real.add_one_le_exp (-(n : ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ haa hbb t) hn'.le).trans
  rw [← Real.exp_nat_mul, mul_comm, ← le_div_iff₀ hn']
  apply (Real.le_log_iff_exp_le (div_pos hd hn')).mp
  rw [log_div hd.ne' hn'.ne', mul_neg, ← div_eq_mul_inv, ← neg_div]
  rw [log_div hn'.ne' hd.ne'] at ht
  apply (div_le_iff₀ hn').2
  linarith only [ht]

/-- Allocate half the target error to missing sites and half to the
post-coverage entropy contraction. The times t and s count site updates. -/
theorem cover_mixing (hn : 0 < n) (hc : 0 < C) (hat : Tensorises f μ C)
    (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1) (hμ : ∑ x, μ x = 1)
    (hK : 1 < K) (hd : ∀ l : List (Fin n), (∀ i, i ∈ l) →
      ∀ x, follow f μ ρ l x ≤ K ^ n * μ x)
    {ε : ℝ} (he : 0 < ε) {t s : ℕ}
    (ht : (n : ℝ) * log (2 * n / ε) ≤ (t : ℝ))
    (hs : C * n * (log (n * log K) + 2 * log (2 / ε)) ≤ (s : ℝ)) :
    tv (run f μ ρ (t+s)) μ ≤ ε := by
  have hhalf : 0 < ε / 2 := by positivity
  have ht' : (n : ℝ) * log (n / (ε / 2)) ≤ (t : ℝ) := by
    rw [show (n : ℝ) / (ε / 2) = 2 * n / ε by ring]
    exact ht
  have hs' : C * n * (log (n * log K) + 2 * log (1 / (ε / 2))) ≤ (s : ℝ) := by
    rw [show (1 : ℝ) / (ε / 2) = 2 / ε by ring]
    exact hs
  apply (cover_bound hn hc hat h hρ hμ hK hd hhalf hs' t).trans
  linarith only [coupon hn hhalf ht']

end CoverMixing
