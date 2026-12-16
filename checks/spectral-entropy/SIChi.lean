import SIBase

/-! # Marginal chi-square control
The Hellinger inequality suffices with the required constant because
the ratio cap R = exp(2) K is at least 35/6. -/
noncomputable section
namespace SpectralEntropy
open EntropyBridge Finset
open scoped Real

-- The same elementary inequality used for TV in Mixing.lean.
private theorem hellinger_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a → 0 < b) :
    (√a - √b) ^ 2 ≤ a * Real.log (a / b) - a + b := by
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

lemma cap_lower {K : ℝ} (hk : 1 ≤ K) : 35/6 ≤ Real.exp 2 * K := by
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le hk)
  have hs : (5/4 : ℝ) ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/4) hs 8
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

lemma ratio_sq {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b)
    (hr : 35/6 ≤ R) (hab : a ≤ R*b) :
    b * (a/b - 1)^2 ≤ 2*R * (a * Real.log (a/b) - a + b) := by
  rcases hb.eq_or_lt with he|he
  · subst b
    have hz : a = 0 := by linarith
    simp [hz]
  have h : (√a + √b)^2 ≤ 2*R*b := by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (2*√a - 5*√b),
       mul_le_mul_of_nonneg_right hr hb, hab]
  apply le_of_mul_le_mul_right _ he
  calc
    _ = (a - b)^2 := by field_simp
    _ = (√a - √b)^2 * (√a + √b)^2 := by
      rw [← mul_pow, mul_comm (√a - √b), ← sq_sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (√a - √b)^2 * (2*R*b) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc (2*R), mul_left_comm (2*R)]
      exact mul_le_mul_of_nonneg_right (hellinger_term ha hb hs) (by
        have : 0 ≤ R := by linarith
        positivity)

theorem chi_bound {X : Type} [Fintype X] {ν μ : X → ℝ} {K : ℝ}
    (hs : Supported ν μ) (hn : ∑ a, ν a = 1) (hp : ∑ a, μ a = 1)
    (hk : 1 ≤ K) (hr : ∀ a, ν a ≤ Real.exp 2 * K * μ a) :
    (∑ a, μ a * (ν a / μ a - 1)^2) ≤ 2 * (Real.exp 2 * K) * kl ν μ := by
  have h := sum_le_sum (s := univ) fun a _ =>
    ratio_sq (hs.left a) (hs.right a) (hs.support a) (cap_lower hk) (hr a)
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, hn, hp, sub_add_cancel] at h
  exact h
end SpectralEntropy
