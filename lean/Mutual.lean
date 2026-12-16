import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two tests in Deletion-Separation

On a live edge, `B` is the number of choices before rewards, `R` the reward
and `a = R / B`. The hypotheses in `reciprocal_edge` specify the two
one-site conditional estimates, the finite mixture after removing the edge
bonus, its change of measure, and the projection test for the reciprocal
event. The conclusion is a bound on the deletion weights with an explicit
error in the exponent. No assertion about the graph recursion is assumed.

The final two lemmas verify the sextic calculation for three labels.
-/

noncomputable section

namespace Mutual

open Real

/-- The reward and the exponent depend only on the original number of choices.
They are fixed before choosing the edge and before pinning any site. -/
def reward (B : ℝ) : ℝ := B ^ (1 / 3 : ℝ)

def alpha (B : ℝ) : ℝ := reward B / B

def edgeExponent (B : ℝ) : ℝ :=
  2 * (log B + log (1 - alpha B)) / (2 * log B - log (reward B) - log (1 - 5 * alpha B)) - 1

theorem reward_properties {B : ℝ} (hB : 1001 ≤ B) :
    1 ≤ reward B ∧ reward B ^ 3 = B := by
  unfold reward
  constructor
  · exact one_le_rpow (by linarith) (by norm_num)
  · rw [← rpow_mul_natCast (show 0 ≤ B by linarith)]
    norm_num

/-- For cubic rewards the smallness hypothesis holds as soon as B exceeds 1000. -/
theorem cubic_cutoff {B R : ℝ} (hB : 1000 < B) (hR : 1 ≤ R) (hc : R ^ 3 = B) :
    R / B < 1 / 100 := by
  have hr : 0 < R := by linarith
  have h : 10 < R := by
    by_contra! hle
    have hq : 0 ≤ R ^ 2 + 10 * R + 100 := by positivity
    linarith only [hB, hc, mul_nonneg (sub_nonneg.mpr hle) hq]
  have hs : 100 < R ^ 2 := by linarith only [mul_lt_mul_of_pos_right h hr, h]
  apply (div_lt_iff₀ (show 0 < B by linarith)).2
  linarith only [hc, mul_lt_mul_of_pos_right hs hr]

/-- The larger of the two marginal probabilities satisfies the same scalar bound. -/
theorem marginal_bound {B R p q : ℝ} (hR : 1 ≤ R) (hBR : R < B)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : B * p ≤ 1 + (R - 1) * q) (hj : B * q ≤ 1 + (R - 1) * p) :
    p ≤ 1 / (B - R) ∧ q ≤ 1 / (B - R) := by
  have hd := sub_pos.mpr hBR
  rcases le_total p q with h | h
  · have hq' : q ≤ 1 / (B - R) := by
      apply (le_div_iff₀ hd).2
      linarith only [hj, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hR), hq]
    exact ⟨h.trans hq', hq'⟩
  · have hp' : p ≤ 1 / (B - R) := by
      apply (le_div_iff₀ hd).2
      linarith only [hi, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hR), hp]
    exact ⟨hp', h.trans hp'⟩

/-- Sum the probability bounds for neighbours choosing one specified endpoint. -/
theorem incoming_bound {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    {B R : ℝ} (hBR : R < B) (hsmall : 2 * R ≤ B) (hc : (s.card : ℝ) ≤ B)
    (hp : ∀ i ∈ s, p i ≤ 1 / (B - R)) : (∑ i ∈ s, p i) ≤ 2 := by
  calc
    _ ≤ ∑ _i ∈ s, 1 / (B - R) := Finset.sum_le_sum hp
    _ = (s.card : ℝ) / (B - R) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ 2 := (div_le_iff₀ (sub_pos.mpr hBR)).2 (by linarith)

/-- Conditional probability of reciprocity given all other choices, with the
edge bonus removed. The arguments are counts of other incoming choices. -/
def pairProb (B R u v : ℝ) : ℝ :=
  1 / ((B + (R - 1) * u) * (B + (R - 1) * v))

theorem pairProb_bounds {B R u v : ℝ} (hB : 0 < B) (hR : 1 ≤ R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    B - R * (u + v) ≤ B ^ 3 * pairProb B R u v ∧
    B ^ 2 * pairProb B R u v ≤ 1 := by
  let x := (R - 1) * u
  let y := (R - 1) * v
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hR) hu
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hR) hv
  have hd : 0 < (B + x) * (B + y) := by positivity
  change B - R * (u + v) ≤ B ^ 3 * (1 / ((B + x) * (B + y))) ∧
    B ^ 2 * (1 / ((B + x) * (B + y))) ≤ 1
  rw [mul_one_div, mul_one_div]
  constructor
  · have hxy : B - R * (u + v) ≤ B - x - y := by
      dsimp [x, y]
      linarith
    apply hxy.trans
    apply (le_div_iff₀ hd).2
    have h : 0 ≤ B * x ^ 2 + B * x * y + B * y ^ 2 + x ^ 2 * y + x * y ^ 2 :=
      by positivity
    linarith only [h]
  · apply (div_le_iff₀ hd).2
    have h : 0 ≤ B * x + B * y + x * y := by positivity
    linarith only [h]

/-- Average over the exterior configurations of the model without the edge
bonus. Only the first moments of the two incoming counts are used. -/
theorem removed_bounds {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    {B R p₀ : ℝ} (hB : 0 < B) (hR : 1 ≤ R)
    (hw : ∀ z ∈ s, 0 ≤ w z) (h1 : ∑ z ∈ s, w z = 1)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hi : (∑ z ∈ s, w z * u z) ≤ 2) (hj : (∑ z ∈ s, w z * v z) ≤ 2)
    (hp : p₀ = ∑ z ∈ s, w z * pairProb B R (u z) (v z)) :
    B - 4 * R ≤ B ^ 3 * p₀ ∧ B ^ 2 * p₀ ≤ 1 := by
  have hlo := Finset.sum_le_sum (s := s) fun z hz =>
    mul_le_mul_of_nonneg_left (pairProb_bounds hB hR (hu z hz) (hv z hz)).1 (hw z hz)
  have hhi := Finset.sum_le_sum (s := s) fun z hz =>
    mul_le_mul_of_nonneg_left (pairProb_bounds hB hR (hu z hz) (hv z hz)).2 (hw z hz)
  rw [hp, Finset.mul_sum, Finset.mul_sum]
  constructor
  · calc
      B - 4 * R ≤ B * (∑ z ∈ s, w z) -
          R * ((∑ z ∈ s, w z * u z) + (∑ z ∈ s, w z * v z)) := by
        rw [h1]
        linarith only [mul_le_mul_of_nonneg_left (add_le_add hi hj) (show 0 ≤ R by linarith)]
      _ = ∑ z ∈ s, w z * (B - R * (u z + v z)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ _ := hlo.trans_eq (by
        apply Finset.sum_congr rfl
        intro z _
        ring)
  · calc
      _ = ∑ z ∈ s, w z * (B ^ 2 * pairProb B R (u z) (v z)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ _ := hhi
      _ = 1 := by simpa only [mul_one] using h1

/-- Restore the bonus by reweighting just the reciprocal event. -/
theorem restored_bound {B R a p₀ p : ℝ} (hB : 2 ≤ B) (hR : 1 ≤ R)
    (ha : a = R / B) (hsmall : a < 1 / 100)
    (hlo : B - 4 * R ≤ B ^ 3 * p₀) (hhi : B ^ 2 * p₀ ≤ 1)
    (hp : p = R * p₀ / (1 + (R - 1) * p₀)) :
    R * (1 - 5 * a) / B ^ 2 ≤ p := by
  have hB' : 0 < B := by linarith
  have hR' : 0 < R := by linarith
  have ha' : 0 < a := ha.symm ▸ div_pos hR' hB'
  have hab : a * B = R := (eq_div_iff hB'.ne').mp ha
  have hlow : 1 - 4 * a ≤ B ^ 2 * p₀ := by
    apply le_of_mul_le_mul_right _ hB'
    linarith only [hab, hlo]
  have hp₀ : 0 < p₀ := by
    apply pos_of_mul_pos_right _ (sq_nonneg B)
    linarith only [hlow, hsmall]
  have hu : (R - 1) * p₀ ≤ a := by
    apply le_of_mul_le_mul_right _ (pow_pos hB' 2)
    have h := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hR)
    have he := congrArg (fun t : ℝ => t * B) hab
    dsimp at he
    linarith only [h, he, mul_le_mul_of_nonneg_left hB hR'.le, hR]
  have hd : 0 < 1 + (R - 1) * p₀ :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr hR) hp₀.le)
  have hk : (1 - 5 * a) * (1 + (R - 1) * p₀) ≤ B ^ 2 * p₀ := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_right hu 1)
      (show 0 ≤ 1 - 5 * a by linarith)
    linarith only [h, hlow, sq_nonneg a]
  rw [hp]
  apply (div_le_div_iff₀ (pow_pos hB' 2) hd).2
  linarith only [mul_le_mul_of_nonneg_left hk hR'.le]

/-- KL divergence of a law conditioned on an event of mass e.
The sum runs over that event because the conditional law vanishes elsewhere.
The identity also handles zero reference masses within the event. -/
theorem conditional_kl {ι : Type*} (E : Finset ι) (w : ι → ℝ) {e : ℝ}
    (he : 0 < e) (hmass : e = ∑ i ∈ E, w i) :
    (∑ i ∈ E, w i / e * log (w i / e / w i)) = -log e := by
  calc
    _ = ∑ i ∈ E, w i / e * (-log e) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hw : w i = 0
      · simp [hw]
      · rw [show w i / e / w i = e⁻¹ by field_simp, log_inv]
    _ = -log e := by
      rw [← Finset.sum_mul]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← hmass, mul_inv_cancel₀ he.ne', one_mul]

/-- On the reciprocal event both chosen marginals are point masses.
Discarding the other non-negative terms in the projection inequality
leaves this two-site test in terms of the three probabilities. -/
theorem event_projection {ι : Type*} (E : Finset ι) (w : ι → ℝ) {e p q r t : ℝ}
    (he : 0 < e) (hmass : e = ∑ i ∈ E, w i)
    (hproj : r * log (1 / p) + t * log (1 / q) ≤
      ∑ i ∈ E, w i / e * log (w i / e / w i)) :
    r * (-log p) + t * (-log q) ≤ -log e := by
  simpa only [conditional_kl E w he hmass, one_div, log_inv] using hproj

/-- A quantitative substitute for the logarithm expansion at zero. -/
theorem log_one_sub_bounds {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1 / 2) :
    -2 * x ≤ log (1 - x) ∧ log (1 - x) ≤ 0 := by
  have hp : 0 < 1 - x := by linarith
  constructor
  · have h : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [← one_div]
      apply (div_le_iff₀ hp).2
      linarith only [mul_le_mul_of_nonneg_left hs hx]
    linarith only [h, one_sub_inv_le_log_of_pos hp]
  · exact log_nonpos hp.le (by linarith)

/-- Lower bound for the marginal divergence of a site forced to a specified choice. -/
theorem marginal_cost {B a p : ℝ} (hB : 0 < B) (ha : a < 1) (hp : 0 < p)
    (hm : p ≤ 1 / (B * (1 - a))) :
    log B + log (1 - a) ≤ -log p := by
  have h := log_le_log hp hm
  rw [one_div, log_inv, log_mul hB.ne' (sub_pos.mpr ha).ne'] at h
  linarith

/-- Upper bound for the joint divergence of the law conditional on the event. -/
theorem event_cost {B R a p : ℝ} (hB : 0 < B) (hR : 0 < R) (ha : a < 1 / 100)
    (hp : R * (1 - 5 * a) / B ^ 2 ≤ p) :
    -log p ≤ 2 * log B - log R - log (1 - 5 * a) := by
  have hs : 0 < 1 - 5 * a := by linarith
  have h := log_le_log (div_pos (mul_pos hR hs) (sq_pos_of_pos hB)) hp
  rw [log_div (mul_pos hR hs).ne' (sq_pos_of_pos hB).ne',
    log_mul hR.ne' hs.ne', log_pow, Nat.cast_ofNat] at h
  linarith

/-- Turn two one-sided estimates into the precise exponent of the edge test.
Here L and U stand for the marginal lower and joint upper bounds, respectively. -/
theorem exponent_bound {B R a L U : ℝ} (hB : 2 ≤ B) (hR : R ^ 3 = B)
    (ha : 0 ≤ a) (hsmall : a < 1 / 100)
    (hL : L = log B + log (1 - a))
    (hU : U = 2 * log B - log R - log (1 - 5 * a)) :
    0 < L ∧ 0 < U ∧ 0 < 2 * L / U - 1 ∧ 2 * L / U - 1 ≤ 1 / 5 ∧
    (1 / 5 - (2 * L / U - 1)) * log B ≤ 10 * a := by
  have hB' : 0 < B := by linarith
  have hlog : 1 / 2 ≤ log B := by
    have h : B⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      apply (div_le_iff₀ hB').2
      linarith only [hB]
    linarith only [h, one_sub_inv_le_log_of_pos hB']
  have hcube : log B = 3 * log R := by
    rw [← hR, log_pow, Nat.cast_ofNat]
  obtain ⟨h1, h2⟩ := log_one_sub_bounds ha (by linarith)
  obtain ⟨h3, h4⟩ := log_one_sub_bounds (show 0 ≤ 5 * a by positivity) (by linarith)
  have hl : log B - 2 * a ≤ L := by linarith only [hL, h1]
  have hul : 5 / 3 * log B ≤ U := by linarith only [hU, h4, hcube]
  have huu : U ≤ 5 / 3 * log B + 10 * a := by linarith only [hU, h3, hcube]
  have hUp : 0 < U := by linarith only [hul, hlog]
  refine ⟨by linarith only [hl, hlog, hsmall], hUp, ?_, ?_, ?_⟩
  · apply sub_pos.mpr
    apply (lt_div_iff₀ hUp).2
    linarith only [huu, hl, hlog, hsmall]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hUp).2
    linarith only [hul, hL, h2]
  · apply le_of_mul_le_mul_right _ hUp
    have h : (1 / 5 - (2 * L / U - 1)) * log B * U =
        (6 / 5 * U - 2 * L) * log B := by field_simp; ring
    rw [h]
    have h' : 6 / 5 * U - 2 * L ≤ 16 * a := by linarith only [huu, hl]
    linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ log B by linarith),
      mul_le_mul_of_nonneg_left hul ha, mul_nonneg ha (show 0 ≤ log B by linarith)]

/-- The competitor is the reference law conditioned on mutual choice.
The projection inequality restricted to the two chosen sites is exactly
the last hypothesis. The reward condition uses the equivalent cubic form. -/
theorem reciprocal_edge {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    {B R a p q p₀ e r t : ℝ}
    (hB : 2 ≤ B) (hR : 1 ≤ R) (hcube : R ^ 3 = B)
    (ha : a = R / B) (hsmall : a < 1 / 100)
    (hp : 0 < p) (hq : 0 < q)
    (hip : B * p ≤ 1 + (R - 1) * q) (hjq : B * q ≤ 1 + (R - 1) * p)
    (hw : ∀ z ∈ s, 0 ≤ w z) (h1 : ∑ z ∈ s, w z = 1)
    (hu : ∀ z ∈ s, 0 ≤ u z) (hv : ∀ z ∈ s, 0 ≤ v z)
    (hi : (∑ z ∈ s, w z * u z) ≤ 2) (hj : (∑ z ∈ s, w z * v z) ≤ 2)
    (hpair : p₀ = ∑ z ∈ s, w z * pairProb B R (u z) (v z))
    (hbonus : e = R * p₀ / (1 + (R - 1) * p₀))
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hproj : r * (-log p) + t * (-log q) ≤ -log e) :
    r + t ≤ 2 / (1 + (2 * (log B + log (1 - a)) /
      (2 * log B - log R - log (1 - 5 * a)) - 1)) := by
  have hB' : 0 < B := by linarith
  have hR' : 0 < R := by linarith
  have ha' : 0 < a := by rw [ha]; exact div_pos hR' hB'
  have hab : a * B = R := (eq_div_iff hB'.ne').mp ha
  have ha1 : a < 1 := by linarith
  have hbr : B - R = B * (1 - a) := by linarith only [hab]
  have hBR : R < B := sub_pos.mp (hbr.symm ▸ mul_pos hB' (sub_pos.mpr ha1))
  have hm := marginal_bound hR hBR hp.le hq.le hip hjq
  rw [hbr] at hm
  have hmi := marginal_cost hB' ha1 hp hm.1
  have hmj := marginal_cost hB' ha1 hq hm.2
  have h0 := removed_bounds s w u v hB' hR hw h1 hu hv hi hj hpair
  have he := restored_bound hB hR ha hsmall h0.1 h0.2 hbonus
  have hd := event_cost hB' hR' hsmall he
  let L := log B + log (1 - a)
  let U := 2 * log B - log R - log (1 - 5 * a)
  obtain ⟨hl, hu', _, _, _⟩ :=
    exponent_bound (L := L) (U := U) hB hcube ha'.le hsmall rfl rfl
  change r + t ≤ 2 / (1 + (2 * L / U - 1))
  have hcost : (r + t) * L ≤ U := by
    dsimp [L, U]
    linarith only [mul_le_mul_of_nonneg_left hmi hr, mul_le_mul_of_nonneg_left hmj ht,
      hproj, hd]
  have heq : 2 / (1 + (2 * L / U - 1)) = U / L := by
    rw [show 1 + (2 * L / U - 1) = 2 * L / U by ring]
    field_simp
  rw [heq]
  exact (le_div_iff₀ hl).2 hcost

/-- Explicit one-sided error from the limiting power 1/5. -/
theorem exponent_precision {B : ℝ} (hB : 1001 ≤ B) :
    0 < edgeExponent B ∧ edgeExponent B ≤ 1 / 5 ∧
      (1 / 5 - edgeExponent B) * log B ≤ 10 * alpha B := by
  obtain ⟨hr, hc⟩ := reward_properties hB
  have ha : 0 ≤ alpha B := div_nonneg (by linarith) (by linarith)
  have hs : alpha B < 1 / 100 := cubic_cutoff (by linarith) hr hc
  exact (exponent_bound (by linarith) hc ha hs rfl rfl).2.2

theorem exponent_range {B : ℝ} (hB : 1001 ≤ B) :
    0 < edgeExponent B ∧ edgeExponent B ≤ 1 := by
  obtain ⟨h, h', _⟩ := exponent_precision hB
  exact ⟨h, by linarith⟩

/-- Finite data at an edge. The index z ranges over the exterior configurations
after removing this particular reward. Each pair can have its own exterior,
probabilities, and incoming counts. The two coefficients are fixed before
selecting the competitor. -/
def EdgeTest (B r t : ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w u v : ι → ℝ) (p q p₀ e : ℝ),
    0 < p ∧ 0 < q ∧
    B * p ≤ 1 + (reward B - 1) * q ∧ B * q ≤ 1 + (reward B - 1) * p ∧
    (∀ z ∈ s, 0 ≤ w z) ∧ (∑ z ∈ s, w z = 1) ∧
    (∀ z ∈ s, 0 ≤ u z) ∧ (∀ z ∈ s, 0 ≤ v z) ∧
    (∑ z ∈ s, w z * u z) ≤ 2 ∧ (∑ z ∈ s, w z * v z) ≤ 2 ∧
    p₀ = (∑ z ∈ s, w z * pairProb B (reward B) (u z) (v z)) ∧
    e = reward B * p₀ / (1 + (reward B - 1) * p₀) ∧
    0 ≤ r ∧ 0 ≤ t ∧ r * (-log p) + t * (-log q) ≤ -log e

/-- Apply the finite reciprocal-event test at a single edge. -/
theorem edge_cap {B r t : ℝ} (hB : 1001 ≤ B) (test : EdgeTest B r t) :
    r + t ≤ 2 / (1 + edgeExponent B) := by
  obtain ⟨ι, s, w, u, v, p, q', p₀, e, hp, hq, hip, hjq, hw, h1, hu, hv,
    hi, hj, hpair, hbonus, hr, ht, hproj⟩ := test
  obtain ⟨hR, hc⟩ := reward_properties hB
  have hs : alpha B < 1 / 100 := cubic_cutoff (by linarith) hR hc
  exact reciprocal_edge s w u v (by linarith) hR hc rfl hs hp hq hip hjq
    hw h1 hu hv hi hj hpair hbonus hr ht hproj

/-- All live edges have exactly the same exponent, including across pinnings.
The result is in the form of the cap input to Deletion.edge_budget. -/
theorem uniform_cap {q : ℕ} {B : ℝ} (hB : 1001 ≤ B)
    (r : Fin q → ℝ) (edge : Fin q → Fin q → Prop)
    (test : ∀ i j, edge i j → EdgeTest B (r i) (r j)) :
    ∀ i j, edge i j → r i + r j ≤ 2 / (1 + edgeExponent B) := by
  exact fun i j hij => edge_cap hB (test i j hij)

/-- Absorb the loss in the exponent when x = n / h is at most B. -/
theorem exponent_transfer {B x b a : ℝ} (hx : 0 < x) (hxb : x ≤ B)
    (hb : b ≤ 1 / 5) (herr : (1 / 5 - b) * log B ≤ 10 * a) :
    exp (log x / 5) ≤ exp (10 * a) * exp (b * log x) := by
  rw [← exp_add, exp_le_exp]
  linarith only [herr, mul_le_mul_of_nonneg_left (log_le_log hx hxb) (sub_nonneg.mpr hb)]

/-- Convert the abstract deletion lower bound at the edge exponent into a
uniform fifth-power lower bound. The intended argument x is n / h. -/
theorem fifth_power {B x m C : ℝ} (hB : 1001 ≤ B) (hx : 0 < x)
    (hxb : x ≤ B) (hm : 1 ≤ m)
    (hc : x ^ (edgeExponent B) / (3 * exp 1 * m) ≤ C) :
    x ^ (1 / 5 : ℝ) / (3 * exp (11 / 10) * m) ≤ C := by
  obtain ⟨hr, hcub⟩ := reward_properties hB
  have hs : alpha B < 1 / 100 := cubic_cutoff (by linarith) hr hcub
  obtain ⟨_, hb, herr⟩ := exponent_precision hB
  have hpower : x ^ (1 / 5 : ℝ) ≤ exp (1 / 10) * x ^ edgeExponent B := by
    rw [rpow_def_of_pos hx, rpow_def_of_pos hx, mul_one_div, mul_comm (log x)]
    exact (exponent_transfer hx hxb hb herr).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (exp_pos _).le)
  have hm' : 0 < m := by linarith
  apply le_trans _ hc
  rw [show (11 : ℝ) / 10 = 1 / 10 + 1 by norm_num, exp_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_le_mul_of_nonneg_right hpower (show 0 ≤ 3 * exp 1 * m by positivity)]

/-- One summand in the degree-six identity for the three-label edge. -/
def sextic (x y : ℝ) : ℝ := (x - y) ^ 4 * (x ^ 2 + 4 * x * y + y ^ 2)

theorem sextic_identity (x y z : ℝ) :
    72 * (((x ^ 3 + y ^ 3 + z ^ 3) / 3) ^ 2 -
      (((y ^ 2 + z ^ 2) / 2) ^ 3 + ((x ^ 2 + z ^ 2) / 2) ^ 3 +
       ((x ^ 2 + y ^ 2) / 2) ^ 3) / 3) =
      sextic x y + sextic x z + sextic y z := by
  unfold sextic
  ring

theorem three_label_contraction {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (((y ^ 2 + z ^ 2) / 2) ^ 3 + ((x ^ 2 + z ^ 2) / 2) ^ 3 +
      ((x ^ 2 + y ^ 2) / 2) ^ 3) / 3 ≤ ((x ^ 3 + y ^ 3 + z ^ 3) / 3) ^ 2 := by
  have h : 0 ≤ sextic x y + sextic x z + sextic y z := by
    unfold sextic
    positivity
  linarith only [h, sextic_identity x y z]

end Mutual
