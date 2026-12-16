import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Lower bounds for weighted vertex deletion with component splits

This file proves the abstract obstruction in Lemma 1 of
*Limits of a weighted vertex-deletion argument*. We follow the branch in which
all pinned values agree with one fixed feasible assignment. The total
coefficient at a node is denoted by `W`, the number of live sites by `k`, and
the independence number by `h`. The model-specific projection and point-mass
tests enter as hypotheses in `Tree`. No claim about the mixing time
or the optimal entropy constant is an input to this argument.
-/

noncomputable section

namespace Deletion

open Real Finset

/-- Sites above the weight cutoff are independent. Applying the independence
number bound and summing the pointwise estimates bounds the entire budget. -/
theorem edge_budget {q : ℕ} {b h : ℝ} (hb : 0 < b) (r : Fin q → ℝ)
    (edge : Fin q → Fin q → Prop)
    (unit : ∀ i, r i ≤ 1)
    (cap : ∀ i j, edge i j → r i + r j ≤ 2 / (1 + b))
    (indep : ∀ s : Finset (Fin q), (∀ i ∈ s, ∀ j ∈ s, ¬ edge i j) →
      (s.card : ℝ) ≤ h) :
    (1 + b) * ∑ i, r i ≤ (q : ℝ) + b * h := by
  let S := univ.filter fun i => 1 / (1 + b) < r i
  have hs : (S.card : ℝ) ≤ h := by
    apply indep S
    intro i hi j hj e
    have hai : 1 / (1 + b) < r i := (mem_filter.mp hi).2
    have haj : 1 / (1 + b) < r j := (mem_filter.mp hj).2
    have he := cap i j e
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div] at he
    exact (not_lt_of_ge he) (add_lt_add hai haj)
  have p : 0 < 1 + b := by linarith
  calc
    (1 + b) * ∑ i, r i = ∑ i, (1 + b) * r i := by rw [mul_sum]
    _ ≤ ∑ i, ((1 : ℝ) + if i ∈ S then b else 0) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        exact mul_le_of_le_one_right p.le (unit i)
      · rw [if_neg hi, add_zero, mul_comm]
        apply (le_div_iff₀ p).mp
        by_contra! bad
        exact hi (mem_filter.mpr ⟨mem_univ _, bad⟩)
    _ = (q : ℝ) + (S.card : ℝ) * b := by
      rw [sum_add_distrib, ← sum_filter]
      simp
    _ ≤ (q : ℝ) + b * h := by
      rw [mul_comm b]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hs hb.le) _

/-- Unnormalised logarithm of the potential, with its argument truncated
where the derivative vanishes. -/
def logPhi (b x : ℝ) : ℝ :=
  b * (3 * min x (1 / 3) - 1 - log (3 * min x (1 / 3)))

def slope (b x : ℝ) : ℝ := b * (3 - 1 / min x (1 / 3))

/-- The target at a node as a function of the independence ratio. -/
def target (b m x : ℝ) : ℝ := exp (logPhi b x - logPhi b (1 / m))

theorem slope_nonpos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    slope b x ≤ 0 := by
  have hp : 0 < min x (1 / 3) := lt_min hx (by norm_num)
  apply mul_nonpos_of_nonneg_of_nonpos hb.le
  apply sub_nonpos.mpr
  rw [le_div_iff₀ hp]
  linarith [min_le_right x ((1 : ℝ) / 3)]

private theorem tangent_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (3*x - 1 - log (3*x)) + (3 - 1/x) * (y-x) ≤ 3*y - 1 - log (3*y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hid : (3 - 1/x) * (y-x) = 3 * (y-x) - (y/x - 1) := by
    field_simp
  rw [hid, Real.log_mul (by norm_num) hx.ne', Real.log_mul (by norm_num) hy.ne']
  linarith

/-- A supporting line for the logarithm, including at the cutoff. -/
theorem logPhi_support {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    logPhi b x + slope b x * (y - x) ≤ logPhi b y := by
  have ht := tangent_aux (lt_min hx (show (0 : ℝ) < 1 / 3 by norm_num))
    (lt_min hy (show (0 : ℝ) < 1 / 3 by norm_num))
  have hs : slope b x * (min x (1 / 3) - x) = 0 := by
    rcases le_total x (1 / 3) with h | h
    · rw [min_eq_left h, sub_self, mul_zero]
    · unfold slope
      rw [min_eq_right h]
      norm_num
  have hu := mul_le_mul_of_nonpos_left (min_le_left y ((1 : ℝ) / 3))
    (slope_nonpos hb hx)
  calc
    _ ≤ logPhi b x + slope b x * (min y (1 / 3) - min x (1 / 3)) := by
      linarith
    _ ≤ logPhi b y := by
      unfold logPhi slope
      rw [mul_assoc b, ← mul_add]
      exact mul_le_mul_of_nonneg_left ht hb.le

theorem logPhi_antitone {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (hxy : x ≤ y) :
    logPhi b y ≤ logPhi b x := by
  have hy := lt_of_lt_of_le hx hxy
  have h := mul_nonneg_of_nonpos_of_nonpos (slope_nonpos hb hy) (sub_nonpos.mpr hxy)
  linarith [logPhi_support hb hy hx]

/-- A supporting line for the normalised potential. This is the precise
convexity inequality needed when components are split. -/
theorem target_support {b m x y : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    target b m x + (target b m x * slope b x) * (y - x) ≤ target b m y := by
  have h := logPhi_support hb hx hy
  calc
    _ = exp (logPhi b x - logPhi b (1 / m)) * (slope b x * (y - x) + 1) := by
      unfold target
      ring
    _ ≤ exp (logPhi b x - logPhi b (1 / m)) * exp (slope b x * (y - x)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le
    _ ≤ target b m y := by
      rw [← Real.exp_add, target, Real.exp_le_exp]
      linarith

/-- The logarithmic gain forced by one deletion. -/
theorem log_gain {P k : ℝ} (hP : 1 < P) (hPk : P ≤ k) :
    1/P - 1/k ≤ log (P * (k-1) / (k * (P-1))) := by
  have hP0 : 0 < P := by linarith
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hP1 : 0 < P-1 := by linarith
  calc
    1/P - 1/k = (k-P)/(P*k) := by field_simp
    _ ≤ (k-P)/(P*(k-1)) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hPk) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hP0.le)
    _ = 1 - (P * (k-1) / (k * (P-1)))⁻¹ := by field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by positivity)

/-- Turning the projection budget into a lower bound on the gain. -/
theorem gain_from_budget {b k h P : ℝ} (hb : 0 < b)
    (hh : 1 ≤ h) (hhk : h ≤ k) (hP : 1 < P)
    (budget : (1+b)*P ≤ k + b*h) :
    b*(k-h)/(k*(k+b*h)) ≤ log (P * (k-1) / (k * (P-1))) := by
  have hP0 : 0 < P := by linarith
  have hh0 : 0 < h := by linarith
  have hk0 : 0 < k := by linarith
  have hden : 0 < k + b*h := by positivity
  have hPk : P ≤ k := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1+b by linarith)).mp
    linarith [mul_le_mul_of_nonneg_left hhk hb.le]
  calc
    _ = (1+b)/(k+b*h) - 1/k := by field_simp; ring
    _ ≤ 1/P - 1/k := by
      apply sub_le_sub _ le_rfl
      rw [div_le_div_iff₀ hden hP0, one_mul]
      exact budget
    _ ≤ _ := log_gain hP hPk

/-- The potential loses no more than the gain, even if deleting the site
does not decrease the independence number. -/
theorem logPhi_drop {b k h : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hk : 1 < k) (hh : 1 ≤ h) (hhk : h ≤ k) :
    logPhi b (h/k) - logPhi b (h/(k-1)) ≤ b*(k-h)/(k*(k+b*h)) := by
  have hh0 : 0 < h := by linarith
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have ht := logPhi_support hb (div_pos hh0 hk0) (div_pos hh0 hk1)
  rcases le_total (h/k) (1/3) with hcase | hcase
  · have hc : 0 ≤ (2-b)*h - 1 := by
      linarith [mul_le_mul_of_nonneg_right hb1 hh0.le]
    have ha : (k-3*h)*(k+b*h) ≤ (k-1)*(k-h) := by
      linarith only [mul_nonneg hc hk0.le, hh0.le, mul_nonneg hb.le (sq_nonneg h)]
    calc
      _ ≤ -(slope b (h/k) * (h/(k-1) - h/k)) := by linarith
      _ = b*(k-3*h)/(k*(k-1)) := by
        unfold slope
        rw [min_eq_left hcase]
        field_simp
        ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left ha (mul_pos hb hk0).le]
  · have hz : slope b (h/k) = 0 := by
      unfold slope
      rw [min_eq_right hcase]
      norm_num
    rw [hz, zero_mul, add_zero] at ht
    exact le_trans (sub_nonpos.mpr ht)
      (div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hhk)) (by positivity))

/-- The target survives the factor imposed by deletion. -/
theorem target_deletion {b m k h P : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hk : 1 < k) (hh : 1 ≤ h) (hhk : h ≤ k) (hP : 1 < P)
    (budget : (1+b)*P ≤ k + b*h) :
    (P-1) * (k * target b m (h/k)) ≤ P * ((k-1) * target b m (h/(k-1))) := by
  have hP0 : 0 < P := by linarith
  have hP1 : 0 < P-1 := by linarith
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hlog := le_trans (logPhi_drop hb hb1 hk hh hhk)
    (gain_from_budget hb hh hhk hP budget)
  have hg := (Real.le_log_iff_exp_le (by positivity)).mp hlog
  have ht : target b m (h/k) / target b m (h/(k-1)) ≤ P * (k-1) / (k * (P-1)) := by
    unfold target
    rw [← Real.exp_sub, sub_sub_sub_cancel_right]
    exact hg
  rw [div_le_div_iff₀ (show 0 < target b m (h/(k-1)) from exp_pos _) (by positivity)] at ht
  linarith only [ht]

/-- A split can have arbitrarily many parts. No weight can be lost by
passing to the children when their independence numbers add. -/
theorem target_split {q : ℕ} {b m k h : ℝ} (hb : 0 < b) (hk : 0 < k) (hh : 0 < h)
    (sizes ranks : Fin q → ℝ) (hs : ∀ i, 0 < sizes i) (hr : ∀ i, 0 < ranks i)
    (sum_s : ∑ i, sizes i = k) (sum_r : ∑ i, ranks i = h) :
    k * target b m (h/k) ≤ ∑ i, sizes i * target b m (ranks i / sizes i) := by
  let t := target b m (h/k)
  let a := target b m (h/k) * slope b (h/k)
  calc
    _ = ∑ i, (sizes i * t + (ranks i - sizes i * (h/k)) * a) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, ← sum_mul, sum_s, sum_r]
      dsimp only [t]
      field_simp
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hi := hs i
      have ht := target_support (m := m) hb (div_pos hh hk) (div_pos (hr i) hi)
      calc
        _ = sizes i * (t + a * (ranks i / sizes i - h/k)) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ht hi.le

/-- Numerical data left by a deletion proof on the prescribed branch.
In a deletion, `unit` and `cap` are consequences of the projection tests.
The point mass with equal positive local costs gives `cost` after cancellation.
A child with zero weight need not have a proof. The split constructor allows
any finite number of independent parts. -/
inductive Tree (test : ℝ → ℝ → Prop) (m : ℝ) : ℝ → ℝ → ℝ → Prop where
  | terminal {k h W : ℝ} (hk : 0 < k) (hh : 1 ≤ h) (small : k ≤ m)
      (unit : k ≤ W) : Tree test m k h W
  | deletion {q : ℕ} {k h W : ℝ} (r ranks costs : Fin q → ℝ)
      (edge : Fin q → Fin q → Prop)
      (size : k = (q : ℝ)) (hk : 1 < k) (hh : 1 ≤ h) (hhk : h ≤ k)
      (nonneg : ∀ i, 0 ≤ r i) (unit : ∀ i, r i ≤ 1)
      (cap : ∀ i j, edge i j → test (r i) (r j))
      (indep : ∀ s : Finset (Fin q), (∀ i ∈ s, ∀ j ∈ s, ¬ edge i j) →
        (s.card : ℝ) ≤ h)
      (budget : 1 < ∑ i, r i)
      (rank : ∀ i, 0 < r i → 0 < ranks i ∧ ranks i ≤ h)
      (cost : ∑ i, r i * costs i ≤ ((∑ i, r i) - 1) * W)
      (child : ∀ i, 0 < r i → Tree test m (k-1) (ranks i) (costs i)) :
      Tree test m k h W
  | split {q : ℕ} {k h W : ℝ} (sizes ranks costs : Fin q → ℝ)
      (hk : 0 < k) (hh : 0 < h)
      (hs : ∀ i, 0 < sizes i) (hr : ∀ i, 0 < ranks i)
      (sum_s : ∑ i, sizes i = k) (sum_r : ∑ i, ranks i = h)
      (cost : ∑ i, costs i ≤ W)
      (child : ∀ i, Tree test m (sizes i) (ranks i) (costs i)) :
      Tree test m k h W

/-- A certificate obtained after bounding all edge tests by the same cap. -/
abbrev Certificate (b m : ℝ) : ℝ → ℝ → ℝ → Prop :=
  Tree (fun r t => r + t ≤ 2 / (1 + b)) m

/-- Use a model-specific projection test at every edge of every deletion,
leaving the tree of component splits and all costs unchanged. -/
theorem Tree.toCertificate {test : ℝ → ℝ → Prop} {b m k h W : ℝ}
    (tree : Tree test m k h W)
    (conv : ∀ r t, 0 ≤ r → 0 ≤ t → test r t → r + t ≤ 2 / (1 + b)) :
    Certificate b m k h W := by
  induction tree with
  | terminal hk hh small unit => exact Tree.terminal hk hh small unit
  | deletion r ranks costs edge size hk hh hhk nonneg unit cap indep
      budget rank cost _ ih =>
    refine Tree.deletion r ranks costs edge size hk hh hhk nonneg unit ?_
      indep budget rank cost ih
    exact fun i j e => conv _ _ (nonneg i) (nonneg j) (cap i j e)
  | split sizes ranks costs hk hh hs hr sum_s sum_r cost _ ih =>
    exact Tree.split sizes ranks costs hk hh hs hr sum_s sum_r cost ih

/-- The unnormalised induction invariant. -/
theorem certificate_lower {b m k h W : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (tree : Certificate b m k h W) : k * target b m (h/k) ≤ W := by
  induction tree with
  | @terminal k h W hk hh small unit =>
    have hm : 0 < m := lt_of_lt_of_le hk small
    have hratio : 1/m ≤ h/k := by
      rw [div_le_div_iff₀ hm hk]
      linarith [mul_le_mul_of_nonneg_right hh hm.le]
    have ht : target b m (h/k) ≤ 1 := by
      rw [target, Real.exp_le_one_iff]
      exact sub_nonpos.mpr (logPhi_antitone hb (by positivity) hratio)
    exact le_trans (mul_le_of_le_one_right hk.le ht) unit
  | @deletion q k h W r ranks costs edge size hk hh hhk nonneg unit cap indep
      budget rank cost _ ih =>
    have hp := edge_budget hb r edge unit cap indep
    rw [← size] at hp
    have hk1 : 0 < k-1 := by linarith
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr budget)).mp
    refine le_trans (target_deletion hb hb1 hk hh hhk budget hp) ?_
    rw [sum_mul]
    refine le_trans ?_ cost
    apply sum_le_sum
    intro i _
    rcases (nonneg i).eq_or_lt with hz | hi
    · rw [← hz, zero_mul, zero_mul]
    · have hr := rank i hi
      have ht : target b m (h/(k-1)) ≤ target b m (ranks i/(k-1)) := by
        unfold target
        rw [Real.exp_le_exp]
        apply sub_le_sub _ le_rfl
        exact logPhi_antitone hb (div_pos hr.1 hk1)
          (div_le_div_of_nonneg_right hr.2 hk1.le)
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left ht hk1.le).trans (ih i hi)) hi.le
  | @split q k h W sizes ranks costs hk hh hs hr sum_s sum_r cost _ ih =>
    refine le_trans (target_split hb hk hh sizes ranks hs hr sum_s sum_r) ?_
    exact le_trans (sum_le_sum (fun i _ => ih i)) cost

/-- Uniform upper bound on the normalising factor in logarithmic form. -/
theorem logPhi_terminal {b m : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hm : 1 ≤ m) :
    logPhi b (1/m) ≤ log m := by
  have hm0 : 0 < m := by linarith
  have h0 : 0 < 1/m := by positivity
  have h1 : 1/m ≤ 1 := by rw [div_le_iff₀ hm0]; linarith
  have hu : 1/m ≤ 3 * min (1/m) (1/3) := by
    rcases le_total (1/m) (1/3) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have hl := Real.log_le_log h0 hu
  rw [Real.log_div one_ne_zero hm0.ne', Real.log_one] at hl
  calc
    logPhi b (1/m) ≤ b * log m := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      linarith [min_le_right (1/m) ((1 : ℝ)/3)]
    _ ≤ log m := mul_le_of_le_one_left (Real.log_nonneg hm) hb1

/-- The lower bound is uniform as the exponent varies in (0, 1]. -/
theorem logPhi_power {b k h : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hk : 0 < k) (hh : 0 < h) :
    b * log (k/h) - (log 3 + 1) ≤ logPhi b (h/k) := by
  have ht := div_pos hh hk
  have hu : 0 < min (h/k) (1/3) := lt_min ht (by norm_num)
  have hp : (0 : ℝ) < 3 := by norm_num
  have hl := Real.log_le_log (mul_pos hp hu)
    (mul_le_mul_of_nonneg_left (min_le_left (h/k) (1/3)) hp.le)
  rw [Real.log_mul hp.ne' ht.ne', Real.log_div hh.ne' hk.ne'] at hl
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  calc
    _ ≤ b * (log (k/h) - (log 3 + 1)) := by
      linarith [mul_le_mul_of_nonneg_right hb1 (show 0 ≤ log 3 + 1 by linarith)]
    _ ≤ logPhi b (h/k) := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      rw [Real.log_div hk.ne' hh.ne']
      linarith

/-- The explicit power-law bound, including the constant 1/(3 e m). -/
theorem target_power {b m k h : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hm : 1 ≤ m)
    (hk : 0 < k) (hh : 0 < h) :
    (k/h)^b / (3 * exp 1 * m) ≤ target b m (h/k) := by
  have hm0 : 0 < m := by linarith
  have hp : 0 < 3 * exp 1 * m := by positivity
  rw [Real.rpow_def_of_pos (div_pos hk hh), ← Real.exp_log hp, ← Real.exp_sub,
    target, Real.exp_le_exp, Real.log_mul (by positivity) hm0.ne',
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith only [logPhi_power hb hb1 hk hh, logPhi_terminal hb hb1 hm]

/-- Lemma 1, average-coefficient form. -/
theorem average_lower {b m k h W : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hm : 1 ≤ m)
    (hk : 0 < k) (hh : 0 < h) (tree : Certificate b m k h W) :
    (k/h)^b / (3 * exp 1 * m) ≤ W/k := by
  apply le_trans (target_power hb hb1 hm hk hh)
  rw [le_div_iff₀ hk, mul_comm]
  exact certificate_lower hb hb1 tree

/-- In particular, every uniform upper bound on the root coefficients is
at least the displayed power of the ratio of size to independence number. -/
theorem coefficient_lower {q : ℕ} {b m h C : ℝ} (c : Fin q → ℝ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hm : 1 ≤ m) (hq : 0 < (q : ℝ)) (hh : 0 < h)
    (tree : Certificate b m q h (∑ i, c i)) (bound : ∀ i, c i ≤ C) :
    ((q : ℝ)/h)^b / (3 * exp 1 * m) ≤ C := by
  apply le_trans (average_lower hb hb1 hm hq hh tree)
  rw [div_le_iff₀ hq]
  calc
    _ ≤ ∑ _i : Fin q, C := sum_le_sum (fun i _ => bound i)
    _ = _ := by simp [mul_comm]

end Deletion
