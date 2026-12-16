import Connectivity
import Mixing

/-!
# Connected finite supports have a finite one-site entropy bound

Work on the feasible support Ω. The estimate here is instance-specific.
It is only a starting bound for the absorption argument. Constants from
individual paths may grow with their lengths and with inverse atom masses.
-/

noncomputable section
namespace EntropyBridge

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] {ρ μ : Ω → ℝ}

def localSum (v : ι → Ω → X) (ρ μ : Ω → ℝ) : ℝ :=
  ∑ i, residual v ρ μ {i}

theorem local_nonneg (v : ι → Ω → X) (h : Supported ρ μ) (i : ι) :
    0 ≤ residual v ρ μ {i} := by
  let f := outside v {i}
  apply kl_nonneg (h.refresh_right f)
  rw [← marginal_sum f ρ, ← marginal_sum f (refresh f ρ μ), marginal_refresh h f]

/-- A single density differs from its conditional average by at most the
square root of a multiple of the total local cost. -/
theorem density_deviation (v : ι → Ω → X) (h : Supported ρ μ)
    (hn : ∑ x, ρ x = 1) (x : Ω) (i : ι) :
    (ρ x / μ x - refresh (outside v {i}) ρ μ x / μ x) ^ 2 ≤
      (4 / μ x ^ 2) * localSum v ρ μ := by
  let f := outside v {i}
  have hm : ∑ y, refresh f ρ μ y = 1 := by
    rw [← marginal_sum f (refresh f ρ μ), marginal_refresh h f, marginal_sum f ρ, hn]
  have ht : Mixing.tv ρ (refresh f ρ μ) ^ 2 ≤ localSum v ρ μ :=
    (Mixing.tv_sq_le_kl (h.refresh_right f) hn hm).trans
      (Finset.single_le_sum (fun j _ => local_nonneg v h j) (Finset.mem_univ i))
  have hp : |ρ x - refresh f ρ μ x| ≤ 2 * Mixing.tv ρ (refresh f ρ μ) := by
    unfold Mixing.tv
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Finset.single_le_sum (f := fun j => |ρ j - refresh f ρ μ j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ x)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs, mul_pow] at hs
  rw [← sub_div, div_pow, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change (ρ x - refresh f ρ μ x) ^ 2 ≤ _
  linarith only [hs, ht]

private theorem triangle_sq (u v w : ℝ) :
    (u - w)^2 ≤ 2 * ((u - v)^2 + (v - w)^2) := by
  linarith only [sq_nonneg (u - 2 * v + w)]

/-- A single-site edge has a common exterior and therefore a common refreshed
density at its two endpoints. -/
theorem edge_deviation (v : ι → Ω → X) (hp : ∀ x, 0 < μ x)
    (h : Supported ρ μ) (hn : ∑ x, ρ x = 1) {x y : Ω} (edge : Move v x y) :
    (ρ x / μ x - ρ y / μ y)^2 ≤
      2 * (4 / μ x ^ 2 + 4 / μ y ^ 2) * localSum v ρ μ := by
  obtain ⟨i, hi⟩ := edge
  let f := outside v {i}
  have he : f x = f y := by
    funext j
    by_cases hj : j = i
    · simp [f, outside, hj]
    · simp [f, outside, hj, hi j hj]
  have hs : refresh f ρ μ x / μ x = refresh f ρ μ y / μ y := by
    unfold refresh
    rw [he, mul_div_cancel_left₀ _ (hp x).ne', mul_div_cancel_left₀ _ (hp y).ne']
  have hx : (ρ x / μ x - refresh f ρ μ x / μ x)^2 ≤ _ :=
    density_deviation v h hn x i
  have hy := density_deviation v h hn y i
  rw [hs] at hx
  apply (triangle_sq (ρ x / μ x) (refresh f ρ μ y / μ y) (ρ y / μ y)).trans
  rw [sub_sq_comm (refresh f ρ μ y / μ y), mul_assoc (2 : ℝ) (_ + _), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num)

/-- Each path gives a constant independent of the competitor. -/
theorem path_deviation (v : ι → Ω → X) (hp : ∀ x, 0 < μ x)
    {x y : Ω} (p : Relation.ReflTransGen (Move v) x y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : Ω → ℝ, Supported r μ → (∑ z, r z = 1) →
      (r x / μ x - r y / μ y)^2 ≤ B * localSum v r μ := by
  induction p with
  | refl => exact ⟨0, le_rfl, fun r _ _ => by simp⟩
  | @tail y z _ edge ih =>
    obtain ⟨B, hB, hi⟩ := ih
    refine ⟨2 * (B + 2 * (4 / μ y ^ 2 + 4 / μ z ^ 2)), by positivity, ?_⟩
    intro r hr hn
    apply (triangle_sq (r x / μ x) (r y / μ y) (r z / μ z)).trans
    rw [mul_assoc (2 : ℝ) (_ + _), add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hi r hr hn) (edge_deviation v hp hr hn edge)) (by norm_num)

/-- An elementary upper bound by the second moment of pairwise differences
of the density. No positive lower bound on the competitor is necessary. -/
theorem kl_pairwise_bound (hp : ∀ x, 0 < μ x) (hμ : ∑ x, μ x = 1)
    (h : Supported ρ μ) (hn : ∑ x, ρ x = 1) :
    kl ρ μ ≤ ∑ x, μ x * ∑ y, μ y * (ρ x / μ x - ρ y / μ y)^2 := by
  let d (x : Ω) := ρ x / μ x
  have cancel (y : Ω) : μ y * d y = ρ y := mul_div_cancel₀ _ (hp y).ne'
  have variance (a : ℝ) : (a - 1)^2 ≤ ∑ y, μ y * (a - d y)^2 := by
    calc
      (a - 1)^2 =
          ∑ y, (μ y * (a - 1)^2 - 2 * (a - 1) * (ρ y - μ y)) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hμ, hn]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        rw [← cancel y]
        linarith only [mul_nonneg (hp y).le (sq_nonneg (d y - 1))]
  calc
    kl ρ μ ≤ ∑ x, (μ x * (d x - 1)^2 + (ρ x - μ x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hlog : ρ x * Real.log (d x) ≤ ρ x * (d x - 1) := by
        rcases (h.left x).eq_or_lt with hx | hx
        · rw [← hx, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx (hp x))) hx.le
      apply hlog.trans_eq
      rw [← cancel x]
      ring
    _ = ∑ x, μ x * (d x - 1)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hn, hμ, sub_self, add_zero]
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (variance (d x)) (hp x).le

/-- An arbitrary finite connected support has some finite tensorisation
constant. The constant is chosen before the competitor and averaged over
pairs of reference states. This argument makes no uniformity claim. -/
theorem finite_bound (v : ι → Ω → X) (hp : ∀ x, 0 < μ x) (hμ : ∑ x, μ x = 1)
    (connected : ∀ x y, Relation.ReflTransGen (Move v) x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Ω → ℝ, Supported r μ → (∑ z, r z = 1) →
      kl r μ ≤ C * ∑ i, residual v r μ {i} := by
  choose B hB hpath using fun x y => path_deviation v hp (connected x y)
  refine ⟨∑ x, μ x * ∑ y, μ y * B x y, ?_, ?_⟩
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le
      (Finset.sum_nonneg fun y _ => mul_nonneg (hp y).le (hB x y))
  intro r hr hn
  apply (kl_pairwise_bound hp hμ hr hn).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (hp x).le
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpath x y r hr hn) (hp y).le


/-- A single finite seed bound valid for all competitors in a finite family
of pinned problems. The hypotheses are exactly the connectivity tests and
the compatibility of single-site moves under pinning. The sum of the individual
constants is intentionally crude, since absorption removes this dependence. -/
theorem finite_pinned_bound {P : Type*} [Fintype P] (States Sites : P → Type*)
    [∀ p, Fintype (States p)] [∀ p, Fintype (Sites p)] [∀ p, DecidableEq (Sites p)]
    (v : ∀ p, Sites p → States p → X)
    (test : ∀ p, ConnectivityTest (v p))
    (pin : ∀ p i a d, v p i a = v p i d →
      ∃ q, Fintype.card (Sites q) < Fintype.card (Sites p) ∧
        ∃ f : States q → States p, (∀ x y, Move (v q) x y → Move (v p) (f x) (f y)) ∧
          ∃ a' d', f a' = a ∧ f d' = d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p (r : States p → ℝ),
      Supported r (test p).π → (∑ z, r z = 1) →
      kl r (test p).π ≤ C * ∑ i, residual (v p) r (test p).π {i} := by
  have paths := all_pins_connected States Sites v test pin
  choose B hB hlocal using fun p =>
    finite_bound (v p) (test p).positive (test p).norm (paths p)
  refine ⟨∑ p, B p, Finset.sum_nonneg fun p _ => hB p, ?_⟩
  intro p r hr hn
  apply (hlocal p r hr hn).trans
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun q _ => hB q) (Finset.mem_univ p))
    (Finset.sum_nonneg fun i _ => local_nonneg (v p) hr i)

end EntropyBridge
