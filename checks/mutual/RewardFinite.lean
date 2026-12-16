import RewardThreshold
import FullSupport
/-! Extend the path argument of FiniteBound to laws with zeros outside
a connected support. This also covers any finite initial segment. -/
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block CliqueBounds.Bounds
section
variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] {ρ μ : Ω → ℝ}
private theorem triangle_sq (u v w : ℝ) :
    (u - w)^2 ≤ 2 * ((u - v)^2 + (v - w)^2) := by
  linarith only [sq_nonneg (u - 2 * v + w)]

/-- A single-site edge has a common exterior and therefore a common refreshed
density at its two endpoints. -/
theorem edge_deviation (v : ι → Ω → X)
    (h : Supported ρ μ) (hn : ∑ x, ρ x = 1) {x y : Ω} (edge : Move v x y) (hpx : 0 < μ x) (hpy : 0 < μ y) :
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
    rw [he, mul_div_cancel_left₀ _ hpx.ne', mul_div_cancel_left₀ _ hpy.ne']
  have hx : (ρ x / μ x - refresh f ρ μ x / μ x)^2 ≤ _ :=
    density_deviation v h hn x i
  have hy := density_deviation v h hn y i
  rw [hs] at hx
  apply (triangle_sq (ρ x / μ x) (refresh f ρ μ y / μ y) (ρ y / μ y)).trans
  rw [sub_sq_comm (refresh f ρ μ y / μ y), mul_assoc (2 : ℝ) (_ + _), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num)

/-- Each path gives a constant independent of the competitor. -/
theorem path_deviation (v : ι → Ω → X) {μ : Ω → ℝ}
    {x y : Ω} (p : Relation.ReflTransGen (fun w z => Move v w z ∧ 0 < μ w ∧ 0 < μ z) x y) :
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
      (add_le_add (hi r hr hn) (edge_deviation v hr hn edge.1 edge.2.1 edge.2.2)) (by norm_num)

/-- An elementary upper bound by the second moment of pairwise differences
of the density. No positive lower bound on the competitor is necessary. -/
theorem kl_pairwise_bound (hp : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    (h : Supported ρ μ) (hn : ∑ x, ρ x = 1) :
    kl ρ μ ≤ ∑ x, μ x * ∑ y, μ y * (ρ x / μ x - ρ y / μ y)^2 := by
  let d (x : Ω) := ρ x / μ x
  have cancel (y : Ω) : μ y * d y = ρ y := by
    rcases (h.left y).eq_or_lt with hy|hy
    · simp [d,← hy]
    exact mul_div_cancel₀ _ (h.support y hy).ne'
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
        linarith only [mul_nonneg (hp y) (sq_nonneg (d y - 1))]
  calc
    kl ρ μ ≤ ∑ x, (μ x * (d x - 1)^2 + (ρ x - μ x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hlog : ρ x * Real.log (d x) ≤ ρ x * (d x - 1) := by
        rcases (h.left x).eq_or_lt with hx | hx
        · rw [← hx, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx (h.support x hx))) hx.le
      apply hlog.trans_eq
      rw [← cancel x]
      ring
    _ = ∑ x, μ x * (d x - 1)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hn, hμ, sub_self, add_zero]
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (variance (d x)) (hp x)

end
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {R : ℝ}
    {S : Finset V} {ν : (V → V) → ℝ}

theorem paths (hp : Global.Pin v (law V R) S ν) (x y : V → V)
    (hx : 0 < ν x) (hy : 0 < ν y) :
    Relation.ReflTransGen (fun w z => Move v w z ∧ 0 < ν w ∧ 0 < ν z) x y := by
  have pos' (u : V → V) (hu : ∀ k ∉ S, u k = x k) : 0 < ν u := by
    obtain ⟨z,hz,rfl⟩ := hp
    have ha := (given_positive _ (nn R) hx).1
    have he : outside v S u = z := ((agree _ _ _ _).mpr hu).trans ha
    rw [given,if_pos he]
    exact div_pos (law_pos _ _) hz
  let r := fun (w z : V → V) => Move v w z ∧ 0 < ν w ∧ 0 < ν z
  let f (T : Finset V) := fun k => if k ∈ T then y k else x k
  have hpos (T : Finset V) : 0 < ν (f T) := by
    refine pos' _ fun k hk => ?_
    have he : y k = x k := (agree _ _ _ _).mp (Global.pin_fixed hp y x hy hx) k hk
    simp [f,he]
  have aux (T : Finset V) : Relation.ReflTransGen r x (f T) := by
    induction T using Finset.induction_on with
    | empty => simpa [f] using (Relation.ReflTransGen.refl (r:=r) (a:=x))
    | @insert a T _ ih =>
      exact ih.tail ⟨⟨a,fun k hk => by simp [v,f,hk]⟩, hpos _,hpos _⟩
  simpa [f,r] using aux univ

theorem finite_pin (hp : Global.Pin v (law V R) S ν) :
    ∃ C, 0 ≤ C ∧ Global.AT v S ν C := by
  have hν := Global.pin_nonneg (nn R) hp
  have aux (x y : V → V) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ, Supported ρ ν → (∑ z, ρ z = 1) →
      ν x * (ν y * (ρ x / ν x - ρ y / ν y)^2) ≤ B * localSum v ρ ν := by
    rcases (hν x).eq_or_lt with hz|hx
    · exact ⟨0,le_rfl,fun _ _ _ => by simp [← hz]⟩
    rcases (hν y).eq_or_lt with hz|hy
    · exact ⟨0,le_rfl,fun _ _ _ => by simp [← hz]⟩
    obtain ⟨B,hB,hb⟩ := path_deviation v (paths hp x y hx hy)
    refine ⟨ν x * (ν y * B),by positivity,fun ρ hρ hn => ?_⟩
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb ρ hρ hn) hy.le) hx.le
  choose B hB hpath using aux
  refine ⟨∑ x, ∑ y, B x y, sum_nonneg fun x _ => sum_nonneg fun y _ => hB x y,?_⟩
  intro ρ hρ hn
  refine (kl_pairwise_bound hν (Global.pin_norm hp) hρ hn).trans ?_
  rw [pin_cost hp hρ (fun _ _ e => funext e),sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun y _ => hpath x y ρ hρ hn

theorem finite_all (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ S ν, Global.Pin v (law V R) S ν → Global.AT v S ν C := by
  let P := Finset V × (V → Option V)
  let μ (p : P) := given (outside v p.1) (law V R) p.2
  have aux (p : P) : ∃ C, 0 ≤ C ∧ (Global.Pin v (law V R) p.1 (μ p) → Global.AT v p.1 (μ p) C) := by
    by_cases hp : Global.Pin v (law V R) p.1 (μ p)
    · obtain ⟨C,hc,ha⟩ := finite_pin hp
      exact ⟨C,hc,fun _ => ha⟩
    exact ⟨0,le_rfl,fun h => False.elim (hp h)⟩
  choose c hc hv using aux
  refine ⟨∑ p, c p,sum_nonneg fun p _ => hc p,?_⟩
  intro S ν hp
  obtain ⟨z,hz,rfl⟩ := hp
  intro ρ hρ hn
  exact (hv (S,z) ⟨z,hz,rfl⟩ ρ hρ hn).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f:=c) (fun p _ => hc p) (mem_univ (S,z))) (Global.cost_nonneg hρ v S))

end Clique.Range
